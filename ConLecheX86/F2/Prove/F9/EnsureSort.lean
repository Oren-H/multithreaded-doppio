import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F9.EsCode
import ConLecheX86.Prove.F9.EnsureSort
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.F2.Store.WordsAt2
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KSig HD KnotWords)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9.ESort (ensureSortH_sort resL LiveL anyFrame anyAbsorb)

namespace ConLecheX86.F2.Prove.F9.ESort

theorem live_factsE {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {ev : NodeE}
    (hev : st.node? h = some (.e ev)) :
    fld (hdrAt img.us h) 0 8 = tagOf (.e ev) ∧ FieldsOK2 img.us h (.e ev) ∧
      h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 := by
  obtain ⟨ent, hent, hev'⟩ := node?_eq_some hev
  obtain ⟨hH, hF⟩ := hok.arena.node h ent hent
  have h1 := hok.wf2.span h ent hent
  have h2 : 3 ≤ ent.node.units := by
    unfold Node.units
    split
    · exact Nat.le_refl 3
    · have := two_le_words ent.node; omega
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  rw [hev'] at hH hF h2 h1
  refine ⟨hH.tag, hF, ?_, ?_⟩ <;> simp only [Handle] at h1 ⊢ <;> omega

/-- The tag byte of unit `j` (its low byte) is the header field `HdrOK.tag` fixes. -/
theorem tag_byte (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 8 (us.getD j 0#32)).toNat = fld (hdrAt us j) 0 8 := by
  show _ = (BitVec.setWidth 64 (us.getD j 0#32)).toNat / 2 ^ 0 % 2 ^ 8
  have := (us.getD j 0#32).isLt
  simp only [BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]
  omega

/-- The low half of the 64-bit word at unit `j` is unit `j`. -/
theorem u64At_lo (us : List (BitVec 32)) (j : Nat) : BitVec.setWidth 32 (u64At us j) = us.getD j 0 := by
  apply BitVec.eq_of_toNat_eq
  have h0 := (us.getD j 0).isLt
  have h1 := (us.getD (j + 1) 0).isLt
  simp only [BitVec.toNat_setWidth, u64At]
  rw [BitVec.toNat_append_eq_mul_add]
  show ((us.getD (j + 1) 0).toNat * 2 ^ 32 + (us.getD j 0).toNat) % 2 ^ 32 = (us.getD j 0).toNat
  omega

/-! ## The contract -/

variable (V : KView) (K : EnvV → Nat → Bool → KnotH)

section Machine

variable [XHost]

def ensureSortC (n : Nat) : Contract (KArgs V HD) :=
  rmC V ConLecheX86.Prove.F9.ESort.sigES (fun x fe e => ensureSortH (K fe n e) x.d x.i) n

inductive Cut | entry

/-- The one cut: the entry. -/
def cuts (n : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ensure_sort"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ensureSortC V K n).args x s ∧ (ensureSortC V K n).acc x s ∧
        StackOK 0 s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ensureSortC V K n).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-- The region of the entry: every run reaches an outcome of the contract. -/
theorem r_entry {k : Nat} (hk : XInfixAt EsCode.code k) (n : Nat)
    (hw : (whnfC V K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K n x R ra t).Region ((ensureSortC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hli⟩, hrep, hφn, hφt, hlim, hneed⟩,
    ⟨hacc, -, harea⟩, hstk⟩ := hpre
  have hrsp := s.regs.rsp.toBitVec.isLt
  have h16 : x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hpre : (ensureSortC V K n).pre x t.noMem = KCells V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ emp ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) := rfl
  rw [hpre, ← hsp, memRegion_split_below (n := 8) (by omega), ← hr8]
  xrun hk
  refine wpS_callK V (F := ?F) (by xtgt) hw x ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc
    ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hdi, hsi, hli⟩
  case hrep => exact hrep
  case hn => exact hφn
  case htop => exact hφt
  case hlo => exact hlim
  case hneed => show x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea =>
    have := harea.below (n := 16) h16
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by bv_omega] at this
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; omega
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
      (anyAbsorb (anyAbsorb hm'))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    obtain ⟨hv1, hl1⟩ := hres1
    have hok1 := hrep1.1
    obtain ⟨ev, hev⟩ : ∃ ev, σ1.store.node? v1 = some (.e ev) := by
      unfold ConLecheX86.Prove.F7.LiveE Store.viewE? at hl1
      split at hl1
      · exact ⟨_, ‹_›⟩
      · simp at hl1
    obtain ⟨htagf, hfld, hlt, hcap⟩ := live_factsE hok1 hev
    have hv1' : s1.regs.rax.toBitVec.toNat = v1 := hv1
    have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v1 := by
      simp only [BitVec.toNat_setWidth]
      omega
    have hKC : KCells V x.S x.B x1 = (X86WP.Heap.pointsToWords32 x.B x1.img.us) ∗
        (((x.S + 72#64) ↦₆₄ BitVec.ofNat 64 x1.img.top) ∗
        ((x.S + 80#64) ↦₆₄ BitVec.ofNat 64 x1.img.limit) ∗ ((x.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x1.img.limit - 3)) ∗
        HotCellsApp2 x.S x1.img.tapp ∗
        HotCellsLam2 x.S x1.img.tlam ∗
        HotCellsPi2 x.S x1.img.tpi) ∗
        (V.T.cells x.S x1.tv ∗ V.envCells x.S x.B x1.env ∗
          ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x1.hs ∗ V.keptCells x.S x.B x1.kept) := by
      simp only [KCells, StoreCells2, sepConj_assoc]
    have hj : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat < x1.img.us.length := by
      omega
    have hj2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat + 2 < x1.img.us.length := by
      omega
    have hj32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat < 2 ^ 32 := by
      omega
    have hBw : WrOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by
      rw [h15, hgeo1.1.1]; exact hacc.1.2.1
    have hret8 : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
    simp only [KAt]
    rw [hKC, ← h15]
    have hBr : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := fun j hj' => XHost.wr_rd _ (hBw j hj')
    xrun hk
    ·
      xend
      exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.reject hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 (by first | rfl | exact hdf) hkept
        (anyAbsorb (anyAbsorb (anyAbsorb (anyAbsorb (anyFrame hm)))))
    ·
      xend
      rename_i htag
      rw [hrax] at htag
      have h3 : tagOf (.e ev) = 3 := by
        rw [← htagf, ← tag_byte, htag]; rfl
      obtain ⟨u, rfl⟩ : ∃ u, ev = .sort u := by
        cases ev <;> simp [tagOf] at h3 ⊢
      have hf : u64At x1.img.us (v1 + 2) = pack u 0 := hfld
      have hvE : σ1.store.viewE? v1 = some (.sort u) := by unfold Store.viewE?; rw [hev]
      have hdec : (σ1.store.decodeE v1).isSome := hok1.wf.decodes_node hev
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 hdec
      obtain ⟨l, -, hu, hdl⟩ := ConLecheX86.Prove.F10.B3.decodeE_sort_view hvE he'
      obtain ⟨vl, hvl, -⟩ := ConLecheX86.Prove.F10.B3.node_of_decodeL hdl
      have hLive : LiveL σ1.store u := by unfold LiveL; rw [hvl]; rfl
      have hu32 : u < 2 ^ 32 := by simp only [Handle] at hu hlt hcap ⊢; omega
      have hM : ensureSortH (K x.fe n x.e) x.a.d x.a.i x.σ = .ok (u, σ1) := ensureSortH_sort hm1 hvE
      refine rmC.out_ret V u σ1 x1 φ1 ?_ (by first | rfl | exact hdf) hsaved hkept
        ⟨hM, ⟨?_, hLive⟩, hrep1, hgeo1, hext1, hφ1, hext1_pk⟩ ?_
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp]
      · show (BitVec.setWidth 64 (x1.img.us.getD
          ((BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat + 2) 0#32)).toNat = u
        rw [hrax, show x1.img.us.getD (v1 + 2) 0#32 = BitVec.setWidth 32 (u64At x1.img.us (v1 + 2)) from
          (u64At_lo _ _).symm, hf, ConLecheX86.Prove.F10.B3.pack_lo32 hu32 (by decide)]
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        simp only [Handle] at hu32 ⊢
        omega
      · show m ⊨ _
        rw [← hsp, memRegion_split_below (n := 8) (by omega), ← hr8, hKC]
        rw [h15] at hm
        have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (pointsTo64_memRegion _ _))))) hm
        simp only [emp_sepConj]
        xsep hm'

theorem ensureSort_meets {k n : Nat} (hw : (whnfC V K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hk : XInfixAt EsCode.code k) : (ensureSortC V K n).Meets 0 (Kraken.Labels.label! "ensure_sort") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V K n x R ra t).runs_label (fun | .entry => r_entry V K hk n hw x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

theorem ensure_sort_meets_f2 {k n : Nat} (hw : (whnfC V K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ensure_sort k) :
    (ensureSortC V K n).Meets 0 (Kraken.Labels.label! "ensure_sort") :=
  ensureSort_meets V K hw (EsCode.code_eq_text ▸ hk)

theorem ensure_sort_meets_text {k n : Nat} (hw : (whnfC V K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ensure_sort k) :
    (ensureSortC V K n).Meets 0 (Kraken.Labels.label! "ensure_sort") :=
  ensure_sort_meets_f2 V K hw hk

end Machine

end ConLecheX86.F2.Prove.F9.ESort
