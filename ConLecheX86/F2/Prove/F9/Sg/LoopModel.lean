import ConLecheX86.F2.Prove.F9.Sg.Reads
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinSubst

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.NatPins ConLecheX86.Link ConLecheX86.Model.StrGate
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin (CoreLaws scaList)
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinModel

namespace ConLecheX86.F2.Prove.F9.Sg.Loop

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

/-- The model's data fixed for the whole loop. -/
structure LD where
  V : EnvV
  fl : LitFl
  s : Sb
  Q : List CStmt
  u : Option Handle
  fld : GateFld
  inl : Handle × Handle

/-- The data of round `k`: the pin state after its `pn_variant`, the pin list after its variant, the stored value with
the variant's pin, the type pins. -/
structure RD where
  k : Nat
  pst : Pins.PinSt
  rest : List NatOpPinSet
  up : Option (Handle × Handle)
  tps : List (Handle × Handle)

/-- The loop from round `k`. -/
abbrev loopM (C : CoreI) (d : LD) (k : Nat) (pst : Pins.PinSt) (pins : List NatOpPinSet) : WM C.CS Pins.PinSt :=
  gateLoopHF2 C d.V d.fl d.s d.Q d.u d.fld d.inl k pst pins

/-- The round's end after the attempt's answer `b`. -/
def contT (C : CoreI) (d : LD) (r : RD) (b : Bool) : WM C.CS Pins.PinSt :=
  if b then pure r.pst else loopM C d (r.k + 1) r.pst r.rest

/-- The round after the substituted proofs `sps`: the attempt, then `contT`. -/
def afterSps (C : CoreI) (d : LD) (r : RD) (sps : List Handle) : WM C.CS Pins.PinSt :=
  gateTryHF2 C d.V d.fl d.s d.Q r.up r.tps sps >>= contT C d r

/-- The round after its interns: the substitution on the proofs, then `afterSps`. -/
def afterHits (C : CoreI) (d : LD) (r : RD) (prfs : List Handle) : WM C.CS Pins.PinSt :=
  prfSbHF2 C d.s prfs >>= afterSps C d r

/-- The proofs of the op block `f` of the parsed variant `q`. -/
def prfOf (q : Pins.PinSetH) (f : Nat) : List Handle := q.proofs.getD f []

/-- The data of round `v` at the parsed variant `q`. -/
def rdOf (k : Task) (v : Nat) (pst : Pins.PinSt) (rest : List NatOpPinSet) (q : Pins.PinSetH) : RD :=
  ⟨v, pst, rest, upOf k q, ConLecheX86.Prove.F9.PinsC.C16.tpsOf q k.f⟩

variable {C : CoreI}

/-- The round's intern of the pin is a hit of the op block's handle. -/
theorem upH_hit (hL : CoreLaws C) {k : Task} {fld : GateFld} {q : Pins.PinSetH} {ps : NatOpPinSet} {s : C.CS}
    (hwf : (C.store s).WF)
    (hd : k.u ≠ none → (C.store s).decodeE (q.pins.getD k.f 0) = some (fld.pin ps)) :
    upHF2 C fld ps k.u s = .ok (upOf k q, s) := by
  cases hu : k.u with
  | none => simp only [upHF2, upOf, hu]; rfl
  | some u =>
    have h := hd (by rw [hu]; exact Option.some_ne_none u)
    simp only [upHF2, upOf, hu]
    rw [wm_bind_ok (exprH_hit hL hwf h)]
    rfl

/-- **A round's head**: `pn_variant` answered the variant `q`; the interns of its data are hits of the op block's
handles. -/
theorem round_some (hL : CoreLaws C) (d : LD) (k : Task) (hf : FldOK k d.fld) (hu : k.u = d.u) {v : Nat}
    {pst pst₁ : Pins.PinSt} {pins : List NatOpPinSet} {s : C.CS} {q : Pins.PinSetH} {st₁ : Store}
    (hwf : (C.store s).WF) (hin : InlineOK (C.store s) d.inl.1 d.inl.2) (hI : PinInv (C.store s) pst)
    (hP : pins = Pins.pinsOfBuf pst.buf)
    (hpv : Pins.pnVariantF2 d.inl.1 d.inl.2 v (C.store s) pst = .ok (some q, st₁, pst₁)) :
    loopM C d v pst (pins.drop v) s =
      afterHits C d (rdOf k v pst₁ (pins.drop (v + 1)) q) (prfOf q k.f) (C.withStore s st₁) := by
  obtain ⟨w₁, -, -, -, ps₀, hk, hdec⟩ := pnVariant_specF2 hwf hin hI hpv
  obtain ⟨dp, dq, dt⟩ := hf st₁ q ps₀ hdec
  rw [← hP] at hk
  have w₁' : (C.store (C.withStore s st₁)).WF := by rw [hL.sw]; exact w₁
  have hup : upHF2 C d.fld ps₀ d.u (C.withStore s st₁) = .ok (upOf k q, C.withStore s st₁) := by
    rw [← hu]; exact upH_hit hL w₁' (by rw [hL.sw]; exact dp)
  unfold loopM
  rw [drop_of_getElem? hk]
  simp only [gateLoopHF2]
  rw [wm_bind_ok (pnVariantW_ok hpv)]
  simp only
  rw [wm_bind_ok hup]
  rw [wm_bind_ok (typePinsInternH_hit hL w₁' _ (by rw [hL.sw]; exact dt))]
  rw [wm_bind_ok (exprsH_hit hL w₁' (by rw [hL.sw]; exact dq))]
  rfl

/-- **No substitution**: the attempt is made with the op block's own proofs. -/
theorem hits_none (d : LD) (r : RD) (prfs : List Handle) (hs : d.s = none) (s : C.CS) :
    afterHits C d r prfs s = afterSps C d r prfs s := by
  simp only [afterHits, hs, prfSbHF2]
  rfl

/-- **The end of the substitution loop**: the code's walks of every proof answered `sps` at the store `st'`; the model's
one walk gives the same. -/
theorem hits_some (d : LD) (r : RD) {cv : Handle × Handle} (hs : d.s = some cv) {prfs sps : List Handle} {s : C.CS}
    {st' : Store} {N : Name} {R : Expr} (hwf : (C.store s).WF) (dc : (C.store s).decodeN cv.1 = some N)
    (dv : (C.store s).decodeE cv.2 = some R) (h : scaList cv.1 cv.2 prfs (C.store s) = some (sps, st')) :
    afterHits C d r prfs s = afterSps C d r sps (C.withStore s st') := by
  rw [scaList_eq_F prfs hwf dc dv, ← substConstAllListH_eq_F hwf dc dv] at h
  simp only [afterHits, hs, prfSbHF2]
  rw [wm_bind_ok (liftStore_ok h)]

/-- **The attempt succeeded**: the loop ends with the round's pin state. -/
theorem try_true (d : LD) (r : RD) {sps : List Handle} {s s₁ : C.CS}
    (h : gateTryHF2 C d.V d.fl d.s d.Q r.up r.tps sps s = .ok (true, s₁)) :
    afterSps C d r sps s = .ok (r.pst, s₁) := by
  unfold afterSps
  rw [wm_bind_ok h]; rfl

/-- **The attempt failed**: the next round. -/
theorem try_false (d : LD) (r : RD) {sps : List Handle} {s s₁ : C.CS}
    (h : gateTryHF2 C d.V d.fl d.s d.Q r.up r.tps sps s = .ok (false, s₁)) :
    afterSps C d r sps s = loopM C d (r.k + 1) r.pst r.rest s₁ := by
  unfold afterSps
  rw [wm_bind_ok h]; rfl

end

end ConLecheX86.F2.Prove.F9.Sg.Loop
