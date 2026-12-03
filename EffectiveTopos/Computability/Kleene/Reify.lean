module

public import EffectiveTopos.Computability.Kleene.Numbering
public meta import Lean

/-!
# Checked extraction of closed computability derivations

`code_witness%` constructs ordinary `Nat.Partrec.Code` data and a proof of its
complete partial semantics. Each generated component is checked by Lean's kernel;
the elaborator contributes no computation or compiler axiom. It recognizes the
primitive-recursive and partial-recursive basis and the proof transports used by
mathlib's closed computability derivations. Unsupported derivations fail rather
than introducing a witness without a certificate.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxSynthPendingDepth 32

namespace EffectiveTopos.Computability.Kleene.Reify

open Nat.Partrec

theorem total_pair {c d : Code} {f g : ℕ → ℕ}
    (hc : c.eval = fun n => Part.some (f n)) (hd : d.eval = fun n => Part.some (g n)) :
    (Code.pair c d).eval = fun n => Part.some (Nat.pair (f n) (g n)) := by
  funext n
  simp [EffectiveTopos.Computability.Kleene.eval_pair, hc, hd]

theorem total_comp {c d : Code} {f g : ℕ → ℕ}
    (hc : c.eval = fun n => Part.some (f n)) (hd : d.eval = fun n => Part.some (g n)) :
    (Code.comp c d).eval = fun n => Part.some (f (g n)) := by
  funext n
  simp [EffectiveTopos.Computability.Kleene.eval_comp, hc, hd]

theorem total_prec {c d : Code} {f g : ℕ → ℕ}
    (hc : c.eval = fun n => Part.some (f n)) (hd : d.eval = fun n => Part.some (g n)) :
    (Code.prec c d).eval = fun k => Part.some (Nat.unpaired
      (fun a n => n.rec (f a) (fun y ih => g (Nat.pair a (Nat.pair y ih)))) k) := by
  have h (a n : ℕ) : (Code.prec c d).eval (Nat.pair a n) =
      Part.some (n.rec (f a) (fun y ih => g (Nat.pair a (Nat.pair y ih)))) := by
    induction n with
    | zero => simp [Code.eval_prec_zero, hc]
    | succ n ih => simp [Code.eval_prec_succ, ih, hd]
  funext k
  simpa using h k.unpair.1 k.unpair.2

theorem partial_pair {c d : Code} {f g : ℕ →. ℕ} (hc : c.eval = f) (hd : d.eval = g) :
    (Code.pair c d).eval = fun n => Nat.pair <$> f n <*> g n := by
  subst f; subst g; rfl

theorem partial_comp {c d : Code} {f g : ℕ →. ℕ} (hc : c.eval = f) (hd : d.eval = g) :
    (Code.comp c d).eval = fun n => g n >>= f := by
  subst f; subst g; rfl

theorem partial_prec {c d : Code} {f g : ℕ →. ℕ} (hc : c.eval = f) (hd : d.eval = g) :
    (Code.prec c d).eval = Nat.unpaired (fun a n =>
      n.rec (f a) (fun y ih => ih.bind fun i => g (Nat.pair a (Nat.pair y i)))) := by
  subst f; subst g; rfl

theorem partial_rfind {c : Code} {f : ℕ →. ℕ} (hc : c.eval = f) :
    (Code.comp (Code.rfind' c) (Code.pair Code.id Code.zero)).eval =
      fun a => Nat.rfind fun n => (fun m => m = 0) <$> f (Nat.pair a n) := by
  subst f
  funext a
  simp [Code.eval, Seq.seq, pure, PFun.pure, Part.map_id']

theorem unencode_nat {c : Code} {f : ℕ →. ℕ}
    (hc : c.eval = fun n => (Encodable.decode (α := ℕ) n : Part ℕ).bind
      (fun a => (f a).map Encodable.encode)) : c.eval = f := by
  funext n
  simpa [Part.map_id'] using congrFun hc n

theorem total_cast {c : Code} {f g : ℕ → ℕ}
    (hc : c.eval = fun n => Part.some (f n)) (hfg : f = g) :
    c.eval = fun n => Part.some (g n) := by rw [← hfg]; exact hc

theorem partial_cast {c : Code} {f g : ℕ →. ℕ}
    (hc : c.eval = f) (hfg : f = g) : c.eval = g := hc.trans hfg


end EffectiveTopos.Computability.Kleene.Reify

public meta section

namespace EffectiveTopos.Computability.Kleene.Reify

open Nat.Partrec Lean Meta Elab Term

/-- A failed or expensive heuristic match is a miss, never an equality proof. -/
def boundedDefEq (f g : Expr) : MetaM Bool :=
  tryCatchRuntimeEx
    (withoutModifyingState <| withCurrHeartbeats <| withTheReader Core.Context
      (fun context => { context with maxHeartbeats := 5000000 }) (isDefEq f g))
    (fun _ => pure false)

partial def findFunctionEq (e f g : Expr) (fuel : Nat := 10000) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let e := e.headBeta.consumeMData
  let ty ← inferType e
  let ty ← whnf ty
  if ty.isAppOf ``Eq then
    let args := ty.getAppArgs
    if ← boundedDefEq (← inferType args[1]!) (← inferType f) then
      if ← boundedDefEq args[1]! f then
        if ← boundedDefEq args[2]! g then return some e
      if ← boundedDefEq args[1]! g then
        if ← boundedDefEq args[2]! f then return some (← mkAppM ``Eq.symm #[e])
  for a in e.getAppArgs.reverse do
    if ← isProof a then
      if let some found ← findFunctionEq a f g (fuel - 1) then return some found
  if let .proj _ _ a := e then
    return ← findFunctionEq a f g (fuel - 1)
  if let .letE _ _ v b _ := e then
    return ← findFunctionEq (b.instantiate1 v) f g (fuel - 1)
  return none

def unfoldHead (e : Expr) : MetaM Expr := do
  if let .const n ls := e.getAppFn then
    let info ← getConstInfo n
    if let some value := info.value? true then
      return (mkAppN (value.instantiateLevelParams info.levelParams ls) e.getAppArgs).headBeta
  return e

def castParts? (e : Expr) : Option (Expr × Expr) :=
  if (e.isAppOf ``Iff.mp || e.isAppOf ``Iff.mpr) && e.getAppNumArgs == 4 then
    some (e.getAppArgs[2]!, e.getAppArgs[3]!)
  else match e.getAppFn with
    | .proj ``Iff _ pf => if e.getAppNumArgs != 1 then none else some (pf, e.getAppArgs.back!)
    | _ => none

def spec (c prop : Expr) : MetaM Expr := do
  let p ← whnf prop
  unless p.isAppOf ``Nat.Primrec || p.isAppOf ``Nat.Partrec do
    throwError "unsupported specification: {p}"
  let f := p.getAppArgs.back!
  let f ← if p.isAppOf ``Nat.Primrec then
    withLocalDeclD `n (Lean.mkConst ``Nat) fun n => do
      let v ← mkAppM ``Part.some #[mkApp f n]
      mkLambdaFVars #[n] v
    else if p.isAppOf ``Nat.Partrec then pure f
    else throwError "unsupported specification: {p}"
  mkEq (mkApp (Lean.mkConst ``Code.eval) c) f

/-- Replay a logical cast with the semantic predicate in place of computability. -/
def replayPredicates (c cast : Expr) : MetaM Expr := do
  let totalType ← inferType (Lean.mkConst ``Nat.Primrec)
  let partialType ← inferType (Lean.mkConst ``Nat.Partrec)
  let totalDomain := totalType.bindingDomain!
  let partialDomain := partialType.bindingDomain!
  let total ← withLocalDeclD `f totalDomain fun f => do
    let prop ← spec c (mkApp (Lean.mkConst ``Nat.Primrec) f)
    mkLambdaFVars #[f] prop
  let partialPredicate ← withLocalDeclD `f partialDomain fun f => do
    let prop ← spec c (mkApp (Lean.mkConst ``Nat.Partrec) f)
    mkLambdaFVars #[f] prop
  let cast ← Core.transform cast (pre := fun expression => do
    if expression.isConstOf ``Nat.Primrec then return .done total
    if expression.isConstOf ``Nat.Partrec then return .done partialPredicate
    if let .const name _ := expression then
      if #[``_root_.Primrec, ``_root_.Primrec₂, ``_root_.Partrec, ``_root_.Partrec₂,
          ``_root_.Computable, ``_root_.Computable₂].contains name then
        return .visit (← unfoldHead expression)
    return .continue)
  return cast

def replayCast (c cast certificate : Expr) (forward : Bool) : MetaM Expr := do
  let cast ← replayPredicates c cast
  return mkApp (.proj ``Iff (if forward then 0 else 1) cast) certificate

def replaceMotive (c m : Expr) : MetaM Expr :=
  lambdaTelescope m fun xs body => do
    let body ← spec c body
    mkLambdaFVars xs body

def transportExists (e source : Expr) : MetaM Expr := do
  let args := e.getAppArgs
  let alpha := args[0]!
  let a := args[1]!
  let target := args[4]!
  let heq := args[5]!
  let ws := source.getAppArgs[2]!
  let hs := source.getAppArgs[3]!
  let isRec := e.isAppOf ``Eq.rec
  let makeProp := fun b h => do
    whnf (mkAppN args[2]! (if isRec then #[b,h] else #[b]))
  let mw ← withLocalDeclD `b alpha fun b => do
    withLocalDeclD `h (← mkEq a b) fun h => do
      let prop ← makeProp b h
      unless prop.isAppOf ``Exists do throwError "existential motive expected: {prop}"
      mkLambdaFVars #[b,h] prop.getAppArgs[0]!
  let witnessAt := fun b h =>
    mkAppOptM ``Eq.rec #[some alpha, some a, some mw, some ws, some b, some h]
  let mp ← withLocalDeclD `b alpha fun b => do
    withLocalDeclD `h (← mkEq a b) fun h => do
      let prop ← makeProp b h
      mkLambdaFVars #[b,h] (mkApp prop.getAppArgs[1]! (← witnessAt b h))
  let wt ← witnessAt target heq
  let ht ← mkAppOptM ``Eq.rec #[some alpha, some a, some mp, some hs, some target, some heq]
  let targetProp ← whnf (← inferType e)
  mkAppOptM ``Exists.intro #[some targetProp.getAppArgs[0]!,
    some targetProp.getAppArgs[1]!, some wt, some ht]

partial def head (e : Expr) : MetaM Expr := do
  let e := e.headBeta.consumeMData
  if e.isAppOf ``Iff.mp && e.getAppArgs[2]!.isAppOf ``Partrec.nat_iff then return e
  if (castParts? e).isSome then
    let target ← whnf (← inferType e)
    if target.isAppOf ``Nat.Primrec || target.isAppOf ``Nat.Partrec then return e
  if let .letE _ _ v b _ := e then return ← head (b.instantiate1 v)
  if let .proj n i a := e.getAppFn then
    let a ← head a
    let e' := mkAppN (← whnf (.proj n i a)) e.getAppArgs
    if e' == e then throwError "stuck projection in proof: {e.getAppFn}"
    return ← head e'
  if let .const n ls := e.getAppFn then
    if n == ``Exists.choose_spec then
      let hp := e.getAppArgs.back!
      let hp' ← head hp
      unless hp'.isAppOf ``Exists.intro do throwError "could not expose existential: {hp'}"
      let w := hp'.getAppArgs[2]!
      let hw := hp'.getAppArgs[3]!
      let exTy ← whnf (← inferType hp)
      let chosen ← mkAppM ``Exists.choose #[hp]
      let heq ← mkAppM ``Subsingleton.elim #[w,chosen]
      return ← mkAppOptM ``Eq.ndrec #[some exTy.getAppArgs[0]!, some w,
        some exTy.getAppArgs[1]!, some hw, some chosen, some heq]
    if n == ``Eq.rec || n == ``Eq.ndrec then
      let ty ← whnf (← inferType e)
      if ty.isAppOf ``Exists then
        return ← transportExists e (← head e.getAppArgs[3]!)
      return e
    if n == ``Nat.Partrec.of_primrec then return e
    let info ← getConstInfo n
    if let .ctorInfo ci := info then
      if ci.induct == ``Nat.Partrec || ci.induct == ``Nat.Primrec then return e
    if let .recInfo r := info then
      let mut args := e.getAppArgs
      let i := r.getMajorIdx
      if i < args.size then
        args := args.set! i (← head args[i]!)
        let e' := mkAppN e.getAppFn args
        let e'' ← whnf e'
        if e'' != e' then return ← head e''
    else if let some val := info.value? true then
      return ← head (mkAppN (val.instantiateLevelParams info.levelParams ls) e.getAppArgs)
  let e' ← whnf e
  if e' != e then head e' else pure e

def iffTransport? (cast input : Expr) (forward : Bool) : MetaM (Option Expr) := do
  let cast ← head cast
  unless cast.isAppOf ``Eq.rec || cast.isAppOf ``Eq.ndrec do return none
  let args := cast.getAppArgs
  unless args.size == 6 do return none
  let original := args[3]!
  let oldTy ← whnf (← inferType original)
  let newTy ← whnf (← inferType cast)
  unless oldTy.isAppOf ``Iff && newTy.isAppOf ``Iff do return none
  let equation ← unfoldHead args[5]!
  let mut equalities := #[]
  for i in [0:2] do
    let a := oldTy.getAppArgs[i]!
    let b := newTy.getAppArgs[i]!
    let eq? ← if ← boundedDefEq a b then pure (some (← mkEqRefl a))
      else findFunctionEq equation a b
    let some eq := eq? | return none
    equalities := equalities.push eq
  let i := if forward then 0 else 1
  let argument ← mkAppM ``Eq.mpr #[equalities[i]!, input]
  let result := mkApp (.proj ``Iff i original) argument
  return some (← mkAppM ``Eq.mp #[equalities[1-i]!, result])

/-- Best-effort memoization: large proof comparisons are bounded cache misses. -/
structure Cache where
  buckets : Std.HashMap UInt64 (Array (Expr × Expr × Expr)) := {}
  deriving Inhabited

abbrev Compiler := StateRefT Cache MetaM

def lookup (proof : Expr) : Compiler (Option (Expr × Expr)) := do
  for (key, code, certificate) in (← get).buckets[proof.hash]?.getD #[] do
    if (← key.eqvBudgeted proof 1000) == .true then
      return some (code, certificate)
  return none

def remember (proof : Expr) (result : Expr × Expr) : Compiler Unit := do
  modify fun cache =>
    let bucket := cache.buckets[proof.hash]?.getD #[]
    { buckets := cache.buckets.insert proof.hash (bucket.push (proof, result.1, result.2))
    }

partial def compile (pf : Expr) : Compiler (Expr × Expr) := do
  if let some found ← lookup pf then return found
  if pf.isAppOf ``Iff.mp && pf.getAppArgs[2]!.isAppOf ``Partrec.nat_iff then
    let (c, hc) ← compile pf.getAppArgs[3]!
    let f := pf.getAppArgs[2]!.getAppArgs.back!
    let hc := mkAppN (Lean.mkConst ``unencode_nat) #[c, f, hc]
    let hc ← mkAuxTheorem (← inferType hc) hc
    remember pf (c, hc)
    return (c, hc)
  let p ← head pf
  if let some found ← lookup p then
    remember pf found
    return found
  let n := p.getAppFn.constName?.getD Name.anonymous
  let args := p.getAppArgs
  let result ← if p.isAppOf ``Iff.mp && p.getAppArgs[2]!.isAppOf ``Partrec.nat_iff then do
    let (c, hc) ← compile p.getAppArgs[3]!
    let f := p.getAppArgs[2]!.getAppArgs.back!
    pure (c, mkAppN (Lean.mkConst ``unencode_nat) #[c, f, hc])
  else if let some (cast, source) := castParts? p then do
    let forward := p.isAppOf ``Iff.mp || match p.getAppFn with
      | .proj ``Iff 0 _ => true
      | _ => false
    let castHead ← head cast
    if castHead.isAppOf ``Iff.intro then
      compile (mkApp castHead.getAppArgs[if forward then 2 else 3]! source).headBeta
    else
      let (c, hc) ← compile source
      let sourceTy ← whnf (← inferType source)
      let targetTy ← whnf (← inferType p)
      let f := sourceTy.getAppArgs.back!
      let g := targetTy.getAppArgs.back!
      let cast' ← unfoldHead cast
      let replayed? ← try
        let proof ← replayCast c cast' hc forward
        let target ← spec c targetTy
        let typed := mkApp (Lean.mkLambda `_ BinderInfo.default target (.bvar 0)) proof
        checkWithKernel typed
        let proof ← mkAuxTheorem target typed
        pure (some proof)
      catch _ =>
        pure none
      if let some proof := replayed? then
        pure (c, proof)
      else
        let eq? ← findFunctionEq cast' f g
        if let some heq := eq? then
          let lemmaName := if sourceTy.isAppOf ``Nat.Primrec then ``total_cast else ``partial_cast
          pure (c, mkAppN (Lean.mkConst lemmaName) #[c, f, g, hc, heq])
        else
          if let some transported ← iffTransport? cast source forward then
            compile transported
          else
            let p' := match p.getAppFn with
              | .proj name i _ => mkAppN (.proj name i cast') p.getAppArgs
              | _ => mkApp (.proj ``Iff (if forward then 0 else 1) cast') source
            let p' ← unfoldHead p'
            let p' ← whnf p'
            if p' == p then throwError "cannot expose function equality in cast: {cast}"
            compile p'
  else if n == ``Eq.rec || n == ``Eq.ndrec then do
    let (c, hc) ← compile args[3]!
    let replayed? ← try
      let proof ← replayPredicates c (mkAppN p.getAppFn (args.set! 3 hc))
      let target ← spec c (← inferType p)
      let typed := mkApp (Lean.mkLambda `_ BinderInfo.default target (.bvar 0)) proof
      checkWithKernel typed
      pure (some (← mkAuxTheorem target typed))
    catch _ =>
      pure none
    if let some proof := replayed? then
      pure (c, proof)
    else
      try
        let motive ← replaceMotive c args[2]!
        let proof := mkAppN p.getAppFn ((args.set! 2 motive).set! 3 hc)
        pure (c, proof)
      catch _ =>
        let sourceTy ← whnf (← inferType args[3]!)
        let targetTy ← whnf (← inferType p)
        let f := sourceTy.getAppArgs.back!
        let g := targetTy.getAppArgs.back!
        let equality ← unfoldHead args[5]!
        let mut eq? ← if ← boundedDefEq f g then pure (some (← mkEqRefl f))
          else findFunctionEq equality f g
        if eq?.isNone then
          let sourceRaw ← inferType args[3]!
          let targetRaw ← inferType p
          if !sourceRaw.getAppArgs.isEmpty && !targetRaw.getAppArgs.isEmpty then
            let rawF := sourceRaw.getAppArgs.back!
            let rawG := targetRaw.getAppArgs.back!
            if let some rawEq ← findFunctionEq equality rawF rawG then
              let encoder ← withLocalDeclD `raw (← inferType rawF) fun raw => do
                let body := f.replace fun e =>
                  if e.consumeMData == rawF.consumeMData then some raw else none
                mkLambdaFVars #[raw] body
              eq? := some (← mkAppM ``congrArg #[encoder, rawEq])
        let some heq := eq? | throwError "cannot reflect propositional transport: {p}"
        let lemmaName := if sourceTy.isAppOf ``Nat.Primrec then ``total_cast else ``partial_cast
        pure (c, mkAppN (Lean.mkConst lemmaName) #[c, f, g, hc, heq])
  else if n == ``Nat.Partrec.of_primrec then
    compile args.back!
  else if #[``Nat.Primrec.zero, ``Nat.Partrec.zero].contains n then
    let c := Lean.mkConst ``Code.zero
    pure (c, ← mkEqRefl (mkApp (Lean.mkConst ``Code.eval) c))
  else if #[``Nat.Primrec.succ, ``Nat.Partrec.succ].contains n then
    let c := Lean.mkConst ``Code.succ
    pure (c, ← mkEqRefl (mkApp (Lean.mkConst ``Code.eval) c))
  else if #[``Nat.Primrec.left, ``Nat.Partrec.left].contains n then
    let c := Lean.mkConst ``Code.left
    pure (c, ← mkEqRefl (mkApp (Lean.mkConst ``Code.eval) c))
  else if #[``Nat.Primrec.right, ``Nat.Partrec.right].contains n then
    let c := Lean.mkConst ``Code.right
    pure (c, ← mkEqRefl (mkApp (Lean.mkConst ``Code.eval) c))
  else if n == ``Nat.Partrec.rfind then do
    let (c, hc) ← compile args.back!
    let code := mkApp2 (Lean.mkConst ``Code.comp) (mkApp (Lean.mkConst ``Code.rfind') c)
      (mkApp2 (Lean.mkConst ``Code.pair) (Lean.mkConst ``Code.id) (Lean.mkConst ``Code.zero))
    pure (code, mkAppN (Lean.mkConst ``partial_rfind) #[c, args[0]!, hc])
  else if #[``Nat.Primrec.pair, ``Nat.Primrec.comp, ``Nat.Primrec.prec,
      ``Nat.Partrec.pair, ``Nat.Partrec.comp, ``Nat.Partrec.prec].contains n then do
    let (c, hc) ← compile args[args.size - 2]!
    let (d, hd) ← compile args.back!
    let isTotal := n.getPrefix == ``Nat.Primrec
    let (constructor, lemmaName) := if n.getString! == "pair" then
      (``Code.pair, if isTotal then ``total_pair else ``partial_pair)
      else if n.getString! == "comp" then
        (``Code.comp, if isTotal then ``total_comp else ``partial_comp)
      else (``Code.prec, if isTotal then ``total_prec else ``partial_prec)
    pure (mkApp2 (Lean.mkConst constructor) c d, mkAppN (Lean.mkConst lemmaName)
      #[c, d, args[0]!, args[1]!, hc, hd])
  else throwError "unsupported proof head: {n}\n{p}"
  let c ← if result.1.isConst then pure result.1 else withExporting do
    mkAuxDefinitionFor (← mkAuxDeclName (kind := `_program)) result.1 (compile := true)
  let reusedProof := result.2.getAppFn.constName?.any fun name =>
    match name with
    | .str _ component => component.startsWith "_proof_"
    | _ => false
  let hc ← if reusedProof then pure result.2 else
    mkAuxTheorem (← inferType result.2) result.2
  let result := (c, hc)
  remember pf result
  remember p result
  return result

/-- Export the final semantic certificate while retaining internal proof dependencies. -/
def publicCertificate (type value : Expr) : MetaM Expr := do
  let result ← Closure.mkValueTypeClosure type value false
  let name ← withExporting do
    mkAuxLemma result.levelParams.toList result.type result.value
  return mkAppN (mkConst name result.levelArgs.toList) result.exprArgs

elab "code_witness% " p:term : term => withoutExporting do
  let pf ← instantiateMVars (← elabTerm p none)
  let ((c, hc), _) ← (compile pf).run {}
  let ty ← spec c (← inferType pf)
  let hc ← publicCertificate ty hc
  let pred ← withLocalDeclD `c (Lean.mkConst ``Code) fun v => do
    mkLambdaFVars #[v] (← spec v (← inferType pf))
  let _ := ty
  mkAppOptM ``Subtype.mk #[some (Lean.mkConst ``Code), some pred, some c, some hc]

end EffectiveTopos.Computability.Kleene.Reify
