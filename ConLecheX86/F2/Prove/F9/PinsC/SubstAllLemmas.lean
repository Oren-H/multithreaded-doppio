import ConLecheX86.Prove.F9.PinsC.SubstAllLemmas
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllDefs
import ConLecheX86.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllCode
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.F9.PinsC.SubstMemo
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Walk (MemoOK StampsLe slotOf kslot wKey wGen wRes aWords kSlots)

namespace ConLecheX86.F2.Prove.F9.PinsC.SCA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.SCA

open_if_ns ConLecheX86.F2.Prove.F9.PinsC

/-! ## Reading the arena -/

/-- The tag byte of a live node, zero-extended to 32 bits. -/
theorem tag_rd {st : Store} {au : List (BitVec 32)} (har : ArenaOK2 st au) {h : Handle} {v : Node}
    (hv : st.node? h = some v) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (au.getD h 0#32)) = BitVec.ofNat 32 (tagOf v) := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have ht : (au.getD h 0#32).toNat % 256 = tagOf ent.node := har.tag_byte hent
  have := tagOf_lt ent.node
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-! ## The two ways out -/

variable [XHost]

omit [XHost] in
/-- The count word of a level-list node, and its length below `2^32`. -/
theorem ls_count {st : Store} {au : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st au) {us : Nat}
    {l : List Handle} (hl : st.node? us = some (.ls l)) :
    u64At au (us + 2) = BitVec.ofNat 64 l.length ∧ l.length < 2 ^ 32 := by
  obtain ⟨ent, hent, he⟩ := node?_eq_some hl
  have hf := (har.node _ ent hent).2
  have hfit := hwf.fits _ ent hent
  rw [he] at hf hfit
  exact ⟨hf.1, by simpa [Node.fits] using hfit⟩

/-! ## The walk's leaves -/

omit [XHost] in
/-- The node's tag outside the six the entry tests: `e` itself, the store unchanged. -/
theorem scaM_leaf {n r : Handle} {st : Store} {e : Handle} {v : Node} (hv : st.node? e = some v)
    (h4 : tagOf v ≠ 4) (h5 : tagOf v ≠ 5) (h6 : tagOf v ≠ 6) (h7 : tagOf v ≠ 7) (h8 : tagOf v ≠ 8)
    (h11 : tagOf v ≠ 11) : scaM n r st e = some (e, st) := by
  show scaM' n r st e = some (e, st)
  cases hw : st.viewE? e with
  | none => exact scaM_none hw
  | some w =>
    have hv' := node?_of_viewE hw
    rw [hv] at hv'
    cases hv'
    rcases w with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [tagOf] at h4 h5 h6 h7 h8 h11
    · exact scaM_bvar hw
    · exact scaM_fvar hw
    · exact scaM_sort hw
    · exact scaM_natLit hw
    · exact scaM_strLit hw

omit [XHost] in
theorem scaM_const' {n r : Handle} {st : Store} {e c us : Handle} (hv : st.node? e = some (.e (.const c us))) :
    scaM n r st e = some (if c == n && NatPins.isNilLs st us then r else e, st) :=
  scaM_const (ConLecheX86.Link.viewE_of_node hv)

omit [XHost] in
/-- A memo hit gives the walk's value (the store unchanged). -/
theorem scaM_of_hit {n r : Nat} {st : Store} {key : BitVec 64} {res : BitVec 32} {e : Nat} (hk : key.toNat = e)
    (h : ScaP n r st key res) : scaM n r st e = some (res.toNat, st) := by
  obtain ⟨-, m', hgo⟩ := h
  unfold scaM; rw [← hk, hgo]; rfl

theorem pre_eq (T : Tables2) (N : Nat) (x : QArgs T SC0Args) (t : MachineData) :
    (scaB T N).pre x t = (QCells x.x ∗ emp ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) := rfl

/-- A give-up of `subst_const_all`. -/
theorem sc_give {T : Tables2} {N : Nat} {x : QArgs T SC0Args} {R : SepProp} {ra a : Int64} {t st : MachineData}
    (ha : GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hk : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) : (scaB T N).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hk⟩, hm⟩

/-- **A return of `subst_const_all`** with the ghost state `x'`. -/
theorem sc_ret {T : Tables2} {N : Nat} {x : QArgs T SC0Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (x' : QX T) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hms : MakeStep x.x x') (hq' : QRep x')
    (hacc' : T.acc x'.S x'.tv) (hgen : x'.gen = x.x.gen) (hmo : MemoOK (ScaP x.a.n x.a.r x'.st) kSall x'.gen x'.ws)
    (hmod : scaM x.a.n x.a.r x.x.st x.a.e = some (st.regs.rax.toBitVec.toNat, x'.st))
    (hmem : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((QCells x' ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) ∗ R)) :
    (scaB T N).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  refine Satisfies.mono ?_ hmem
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 = emp from memRegion_zero _, emp_sepConj]
  refine sepConj_mono_left ?_
  show _ ⊢ ∃∗ x'' : QX T, ⌜MakeStep x.x x'' ∧ QRep x'' ∧ T.acc x''.S x''.tv ∧ x''.gen = x.x.gen ∧
      MemoOK (ScaP x.a.n x.a.r x''.st) kSall x''.gen x''.ws ∧
      scaM x.a.n x.a.r x.x.st x.a.e = some (st.regs.rax.toBitVec.toNat, x''.st)⌝ ∗
    (QCells x'' ∗ emp ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat))
  refine entails_trans ?_ (sepExists_intro x')
  rw [emp_sepConj]
  exact pure_intro ⟨hms, hq', hacc', hgen, hmo, hmod⟩

end ConLecheX86.F2.Prove.F9.PinsC.SCA
