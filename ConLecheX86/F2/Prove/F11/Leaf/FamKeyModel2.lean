import ConLecheX86.M4b.Positivity
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf

namespace ConLecheX86.F2.Prove.F11.Leaf.FamKeyModel
open_if_ns ConLecheX86.Prove.F11.Leaf.FamKeyModel ConLecheX86.Prove.F11.Leaf ConLecheX86.Prove.F11 ConLecheX86.Prove

open ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ]

omit [IndCtx σ] in
theorem bind_of {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s₁ : σ} {a : α} (h : x s = .ok (a, s₁)) :
    (x >>= f) s = f a s₁ := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e, h]; rfl

/-- The rest of the outer loop from family `i` on. -/
noncomputable def restO (mode : ConLeche.CheckMode) (fe : EnvV) (d : Nat) (us : Handle) (ds cs : List Handle) (i : Nat) :
    AM σ Unit :=
  familyKeyChecksF2 mode fe d us ds (cs.drop i)

/-- The rest of family `i`'s spine from argument `j` on (the telescope at `t`), then the outer rest from `i + 1`. -/
noncomputable def restI (mode : ConLeche.CheckMode) (fe : EnvV) (d : Nat) (us : Handle) (ds cs : List Handle) (i : Nat)
    (t : Handle) (j : Nat) : AM σ Unit :=
  checkSpineAtF2 mode fe d t (ds.drop j) >>= fun _ => restO mode fe d us ds cs (i + 1)

theorem restO_zero (mode : ConLeche.CheckMode) (fe : EnvV) (d : Nat) (us : Handle) (ds cs : List Handle) :
    (restO mode fe d us ds cs 0 : AM σ Unit) = familyKeyChecksF2 mode fe d us ds cs := by
  unfold restO; rw [List.drop_zero]

theorem restO_end (mode : ConLeche.CheckMode) (fe : EnvV) (d : Nat) (us : Handle) (ds cs : List Handle) (i : Nat)
    (h : cs.length ≤ i) : (restO mode fe d us ds cs i : AM σ Unit) = pure () := by
  unfold restO; rw [List.drop_eq_nil_of_le h]; rfl

theorem find_eq {s : σ} (fe : EnvV) (c : Handle) :
    (fe.find? c : AM σ (Option CInfoH)) s = .ok (EnvV.findV (IndCtx.store s) fe c, s) := rfl

theorem viewLsLen_eq {s : σ} (us : Handle) :
    (viewLsLen us : AM σ (Option Nat)) s = .ok ((IndCtx.store s).lsLen? us, s) := rfl

theorem instLP_eq {s : σ} {us : Handle} {vs : List Handle} (hl : (IndCtx.store s).viewLs? us = some vs)
    (ks : List Handle) (e : Handle) :
    (instLPFastF2 coreWalkFuel ks us e : AM σ Handle) s = runStoreW (instLPWTF2 (fun _ _ => true) · ks vs e) s := by
  unfold instLPFastF2 viewLs
  simp only [getStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.bind, Except.pure, hl]

/-- **Family `i` at the key**: found as an IND record whose level count is `us`'s, its telescope `ty` and the level
instance `t0` run: the rest is the spine's from argument 0 at `t0`. -/
theorem restO_key (mode : ConLeche.CheckMode) (fe : EnvV) (d : Nat) (us : Handle) (ds cs : List Handle) (i : Nat)
    {c : Handle} (hc : cs.drop i = c :: cs.drop (i + 1)) {cv : CValH} {caps : IndCapsH} {vs : List Handle}
    {s s1 s2 : σ} {ty t0 : Handle}
    (hf : EnvV.findV (IndCtx.store s) fe c = some (.indInfo cv caps))
    (hl : (IndCtx.store s).viewLs? us = some vs) (hlen : vs.length = cv.levelParams.length)
    (ht : (familyTelescopeF2 mode fe cv caps : AM σ Handle) s = .ok (ty, s1))
    (hl1 : (IndCtx.store s1).viewLs? us = some vs)
    (hp : (runStoreW (instLPWTF2 (fun _ _ => true) · cv.levelParams vs ty) : AM σ Handle) s1 = .ok (t0, s2)) :
    (restO mode fe d us ds cs i : AM σ Unit) s = (restI mode fe d us ds cs i t0 0 : AM σ Unit) s2 := by
  unfold restO restI
  rw [hc, List.drop_zero]
  simp only [familyKeyChecksF2]
  unfold familyKeyCheckF2
  simp only [bind_assoc]
  rw [bind_of (find_eq fe c), hf]
  simp only [bind_assoc]
  rw [bind_of (viewLsLen_eq us)]
  have hls : (IndCtx.store s).lsLen? us = some vs.length := by
    simp only [Store.lsLen?, hl, Option.map_some]
  rw [hls]
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_assoc]
  rw [bind_of ht, bind_of (by rw [instLP_eq hl1]; exact hp)]
  rfl

theorem restI_end (mode : ConLeche.CheckMode) (fe : EnvV) (d : Nat) (us : Handle) (ds cs : List Handle) (i : Nat)
    (t : Handle) (j : Nat) (h : ds.length ≤ j) :
    (restI mode fe d us ds cs i t j : AM σ Unit) = restO mode fe d us ds cs (i + 1) := by
  unfold restI; rw [List.drop_eq_nil_of_le h]
  simp only [checkSpineAtF2, pure_bind]

/-- **One argument of the spine**: the telescope `t` a `forallE` node (domain `ty`, body `b`), the argument `a`'s
type `ta` inferred, `ta` defeq to `ty`, the body instantiated at `a`: the rest from argument `j + 1` at the
instance. -/
theorem restI_step (mode : ConLeche.CheckMode) (fe : EnvV) (d : Nat) (us : Handle) (ds cs : List Handle) (i : Nat)
    {t : Handle} {j : Nat} {a : Handle} (hd : ds.drop j = a :: ds.drop (j + 1)) {ty b ta b' : Handle}
    {s s1 s2 s3 : σ}
    (hv : (IndCtx.store s).viewE? t = some (.forallE ty b))
    (hI : (IndCtx.infer fe d a : AM σ Handle) s = .ok (ta, s1))
    (hD : (IndCtx.defeq fe d ta ty : AM σ Bool) s1 = .ok (true, s2))
    (h1 : (instantiate1FastF2 coreWalkFuel b a 0 : AM σ Handle) s2 = .ok (b', s3)) :
    (restI mode fe d us ds cs i t j : AM σ Unit) s = (restI mode fe d us ds cs i b' (j + 1) : AM σ Unit) s3 := by
  unfold restI
  rw [hd]
  simp only [checkSpineAtF2, bind_assoc]
  have htg : (tagOf t : AM σ ETag) s = .ok (.forallE, s) := by
    simp only [tagOf, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.bind, Except.pure, hv]
  rw [bind_of htg]
  simp only [beq_self_eq_true, ↓reduceIte, bind_assoc]
  have hvb : (viewBind t : AM σ (Option (Handle × Handle))) s = .ok (some (ty, b), s) := by
    simp only [viewBind, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.bind, Except.pure, hv]
  rw [bind_of hvb]
  simp only [bind_assoc]
  rw [bind_of (show (inferTypeCore mode fe checkFuel d a : AM σ Handle) s = .ok (ta, s1) from hI)]
  rw [bind_of (show (isDefEqCore mode fe checkFuel d ta ty : AM σ Bool) s1 = .ok (true, s2) from hD)]
  simp only [↓reduceIte, bind_assoc]
  rw [bind_of h1]

end ConLecheX86.F2.Prove.F11.Leaf.FamKeyModel
