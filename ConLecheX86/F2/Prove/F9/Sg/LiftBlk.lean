import ConLecheX86.F2.Prove.F9.Sg.LiftCheck
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinGuardsW

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells DeclImg)
open ConLecheX86.Model.StrGate
open ConLecheX86.Prove.F9.PinsC (DTArgs DTCells dtPins pinN pinT NameNode ExprNode)
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

variable [XHost] {A : ArmsIR}

/-! ## `dm_tp_check` -/

/-- **`dm_tp_check`** at the arms' form. -/
theorem tpCheckA_of {W : BitVec 64} {l : Int64} (hc : (dmTpCheckCR A W).Meets 0 l) : (tpCheckA A W).Meets 0 l := by
  refine Contract.Meets.refine hc ?_
  intro y t mm R hargs hacc _
  obtain ⟨h14, h15, hrg, hlo, hnd⟩ := hargs
  refine ⟨⟨y.S, y.B, y.d, y.σ, y.g, y.lo, ⟨y.a.k, y.a.f, y.a.q⟩⟩, emp, ?_, ⟨h14, h15, ?_, hlo, hnd⟩, hacc, ?_,
    fun _ _ => trivial, fun _ _ h => h⟩
  · rw [sepConj_emp]; exact entails_refl _
  · exact ⟨hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2⟩
  · intro s
    rw [sepConj_emp]
    exact entails_refl _

/-! ## A family of contracts -/

/-- The contract of a family, the index a part of the ghost. -/
def famC {ι α : Type} (c : ι → Contract α) : Contract (ι × α) where
  pre x t := (c x.1).pre x.2 t
  args x t := (c x.1).args x.2 t
  post x t s := (c x.1).post x.2 t s
  res x t s := (c x.1).res x.2 t s
  ends x t a s := (c x.1).ends x.2 t a s
  acc x t := (c x.1).acc x.2 t

/-- A routine that meets every contract of a family meets the family's. -/
theorem famC_meets {ι α : Type} {c : ι → Contract α} {d : Nat} {l : Int64} (h : ∀ i, (c i).Meets d l) :
    (famC c).Meets d l := fun x R ra t => h x.1 x.2 R ra t

/-! ## The type pins of a parsed variant -/

omit [XHost] in
/-- The type pins of any field of a decoding variant are name nodes and expression nodes. -/
theorem tps_nodes {st : Store} {q : Pins.PinSetH} {ps : NatOpPinSet} (h : Pins.decSet st q = some ps) (f : Nat) :
    ∀ p ∈ ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f, NameNode st p.1 ∧ ExprNode st p.2 := by
  intro p hp
  simp only [Pins.decSet, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, -, -, -, -, lt, ht, -⟩ := h
  have ht' : q.typePins.mapM (·.mapM (DivModPinModel.tpDec st)) = some lt := by rw [← ht]
  have hp' : p ∈ q.typePins.getD f [] := @id (p ∈ q.typePins.getD f []) hp
  have hf : f < q.typePins.length := by
    rcases Nat.lt_or_ge f q.typePins.length with h | h
    · exact h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at hp'; simp at hp'
  have hmem : q.typePins.getD f [] ∈ q.typePins := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf]; exact List.getElem_mem hf
  obtain ⟨l1, hl1⟩ := ConLecheX86.Link.mapM_some_mem ht' hmem
  exact gw_tp_nodes hl1 p hp'

/-! ## `dm_tp_guard` -/

/-- The arguments of `dm_tp_guard` at an op block: the count of its type pins and their words. -/
def dtOf (W : BitVec 64) (recs : List (BitVec 64)) (b : BlkA) : DTArgs :=
  ⟨W + BitVec.ofNat 64 (8 * gw_blkW b.k b.f), (ConLecheX86.Prove.F9.PinsC.C16.tpsOf b.q b.f).length,
    (recs.drop (gw_blkW b.k b.f + 12)).take (ConLecheX86.Prove.F9.PinsC.C16.tpsOf b.q b.f).length⟩

/-- **`dm_tp_guard`** at the arms' form. -/
theorem tpGuardA_of {T : Tables2} {W : BitVec 64} {l : Int64} (hP : PinsCIR A T) (hV : PinsVIR A T W)
    (hTno : ∀ S vi, SepProp.NoRO (T.cells S vi)) (hc : (dmTpGuardC T).Meets 0 l) : (tpGuardA A W).Meets 0 l := by
  have hfam := famC_meets (fun recs : List (BitVec 64) =>
    DivModPinG.qC_lend hc hTno (gw_own W recs) (gw_own_lends W recs))
  refine ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res hfam ?_
  intro y t mm R hargs hacc hsat
  obtain ⟨h14, h15, ⟨⟨hdi, hk8, hfN, hq⟩, hfl⟩, hlo, hnd⟩ := hargs
  obtain ⟨⟨hA, -⟩, hsa⟩ := hacc
  have hH : VHeldR A y.S y.B y.σ y.g := vheld_ofR A hsat (by simp only [tpGuardA, amCR, ACellsR]; xent)
  obtain ⟨x, recs, F, hsplit, hRok, hWfit, hWacc, hS, hB, hst, hv, hl, hrep, hqa, hck, -⟩ :=
    hV.splitR y.S y.B y.σ y.g y.lo hlo hH
  have hs : SplitAt A y x := by
    refine ⟨hst, hv, hrep, fun hov => ?_⟩
    have h1 := hrep.okv
    rw [hst, hv] at h1
    rw [hv] at hov
    rw [hst]
    exact hP.res y.S y.B y.σ y.g hH x.env h1 hov
  have hob := blk_ok hRok ⟨hdi, hk8, hfN, hq⟩
  obtain ⟨ps0, -, hdec⟩ := blk_dec hV hlo hH hq
  have htpN := tps_nodes hdec y.a.f
  have hf11 : y.a.f < 11 := Nat.lt_of_lt_of_le hfN (Nat.le_of_ble_eq_true rfl)
  have hwfσ : (stOR A y.σ).WF := (wf_of_held hP hlo hH).toWF
  have hbw : gw_blkW y.a.k y.a.f ≤ 1968 := by unfold gw_blkW; lia
  have htl : (ConLecheX86.Prove.F9.PinsC.C16.tpsOf y.a.q y.a.f).length ≤ 4 :=
    @id ((ConLecheX86.Prove.F9.PinsC.C16.tpsOf y.a.q y.a.f).length ≤ 4) hob.2.2.2.2.1
  have hlenR : gw_blkW y.a.k y.a.f + 12 + (ConLecheX86.Prove.F9.PinsC.C16.tpsOf y.a.q y.a.f).length ≤ recs.length := by
    rw [hRok.1]; lia
  obtain ⟨a0, ha0⟩ : ∃ a0 : DTArgs, dtOf W recs y.a = a0 := ⟨_, rfl⟩
  have haA : a0.A = W + BitVec.ofNat 64 (8 * gw_blkW y.a.k y.a.f) := by rw [← ha0]; rfl
  have ham : a0.m = (ConLecheX86.Prove.F9.PinsC.C16.tpsOf y.a.q y.a.f).length := by rw [← ha0]; rfl
  have haps : a0.ps = (recs.drop (gw_blkW y.a.k y.a.f + 12)).take
      (ConLecheX86.Prove.F9.PinsC.C16.tpsOf y.a.q y.a.f).length := by rw [← ha0]; rfl
  have hpsl : a0.ps.length = (ConLecheX86.Prove.F9.PinsC.C16.tpsOf y.a.q y.a.f).length := by
    rw [haps, List.length_take, List.length_drop]; lia
  have hlend : Lends (W ↦₆₄* recs) (DTCells a0) := by
    have h := DivModPinG.lends_dt W recs (gw_blkW y.a.k y.a.f)
      (ConLecheX86.Prove.F9.PinsC.C16.tpsOf y.a.q y.a.f).length a0.ps (by rw [hpsl]; exact hlenR) hob.2.2.1
      (by rw [hpsl]; exact haps)
    rw [← haA, ← ham] at h
    exact h
  have h32 : ∀ p ∈ ConLecheX86.Prove.F9.PinsC.C16.tpsOf y.a.q y.a.f, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32 :=
    fun p hp => ⟨gw_lt32N hwfσ (htpN p hp).1, gw_lt32 hwfσ (htpN p hp).2⟩
  have hdt : dtPins a0 = ConLecheX86.Prove.F9.PinsC.C16.tpsOf y.a.q y.a.f := by
    rw [← ha0]; exact gw_dtPins hob h32 hlenR _
  have hown : gw_own W recs (⟨x, a0⟩ : QArgs T DTArgs) = (W ↦₆₄* recs) := gw_own_pos hlend
  refine ⟨(recs, ⟨x, a0⟩), DeclCells y.S y.d ∗ F, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  · simp only [tpGuardA, amCR, famC, DivModPinG.qLC, lendC, DivModPinG.qPass, hown, hl, ACellsR]
    refine entails_trans (sepConj_mono_left (sepConj_mono_right hsplit)) ?_
    exact Entails.of_eq (by ac_rfl)
  · refine ⟨by rw [hS]; exact h14, by rw [hB]; exact h15, ⟨?_, ?_, ?_, ?_, ?_⟩, hrep, by rw [hl]; exact hnd⟩
    · rw [haA, hdi]; exact gw_blkAddr_eq W y.a.k y.a.f
    · rw [ham]; lia
    · intro _; rw [hpsl, ham]
    · rw [hpsl]; exact htl
    · intro w hw
      have hmw : (pinN w, pinT w) ∈ dtPins a0 := by unfold dtPins; exact List.mem_map_of_mem hw
      rw [hdt] at hmw
      rw [hst]
      exact htpN _ hmw
  · have hWa : WrOK W (8 * 2048) := hWacc hA
    refine ⟨hqa hA, ⟨?_, ?_⟩, by rw [hl]; exact hsa⟩
    · refine RdOK.within_wr hWa ?_
      rw [haA, BitVec.add_assoc, BitVec.add_comm W, BitVec.add_sub_cancel]
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine RdOK.within_wr hWa ?_
      rw [hpsl, haA, BitVec.add_assoc, BitVec.add_comm W, BitVec.add_sub_cancel]
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · intro s hr
    obtain ⟨b, hb, hrb⟩ := hr
    have hmod : coreM A (NatPins.typePinsGuardHF2 A.C (fvxR A y) y.a.fl
        (ConLecheX86.Prove.F9.PinsC.C16.tpsOf y.a.q y.a.f)) y.σ = .ok (b, y.σ) := by
      refine coreM_ro ?_
      rw [← hs.V, ← hdt]
      exact DivModPinModel.typePinsGuardH_of x hs.st.symm hrep.img.wf2 hrep.okv hs.res (hs.fl hfl) (dtPins a0)
        (DivModPinModel.dmTpGuardM_go hb)
    simp only [famC, DivModPinG.qLC, lendC, DivModPinG.qKeep, hown, hl]
    rw [sepConj_assoc, sepConj_left_comm, sepExists_sepConj]
    refine sepExists_elim fun x' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨hcs, hrep'⟩ => ?_
    obtain ⟨g', hent, hg, -, -⟩ := hck x' hcs hrep'
    refine entails_trans ?_ (amCR_post (A := A) (y := y) (t := t.noMem) (s := s) b y.σ g' hmod
      (resZ_of_resB y.σ hrb) hg)
    unfold ACellsR
    refine entails_trans (Entails.of_eq ?_) (sepConj_mono_left (sepConj_mono_right hent))
    ac_rfl

end

end ConLecheX86.F2.Prove.F9.Sg
