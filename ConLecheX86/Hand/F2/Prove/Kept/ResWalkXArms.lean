import ConLecheX86.Hand.F2.Prove.Kept.ResWalkXRun
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.Kept.Fresh.X
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

/-- The memory after a call whose post opens one ghost value under a pure fact. -/
theorem sat_open1 {α : Type} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

variable [XHost]

theorem wpS_open1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (A ∗ B ∗ (C a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_open1 hm; h a hφ m hm'

theorem r_fvar {k : Nat} (hk : XInfixAt rwCode k) (n : Nat)
    (hih : ∀ m, m < n → (resWalkXB m).Meets 0 (Kraken.Labels.label! "res_walk"))
    (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i ty : Nat) :
    (cuts n x R ra t).Region ((resWalkXB n).Outcome 0 x R ra t) (.fvar i ty) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩,
    ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, hv, hty, hdt, hfld⟩ := hpre
  simp only [ArmMem, rwCells] at hmem ⊢
  rw [← h14, ← h15]
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  obtain ⟨hs1, hs2⟩ := hwf.span x.h ent hent
  have hlen : x.us.length = x.st.cap := har.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  have hw3 : 6 ≤ ent.node.units := by rw [hentv]; simp [Node.units, Node.small, Node.words]
  simp only [Handle] at hs1 hs2 hty
  have hB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := h15 ▸ RdOK.of_wr hwB
  have hh : x.h + 3 ≤ x.us.length := by simp only [Handle]; omega
  have hh32 : x.h < 2 ^ 32 := by simp only [Handle]; omega
  simp only [Handle] at hh hh32
  have hr16 : 16 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsub16 : t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 := by bv_omega
  have hsub16' : t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - 16#64 := by bv_omega
  have hstk16 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) := hstk.below (by omega)
  xrun hk
  xcallHe (hih t.regs.rsp.toBitVec.toNat hn) with ({ x with h := ty } : RArgs) (frame := F)
  case hd => omega
  case hmem =>
    simp only [resWalkXB, resWalkCB, rwCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp, hsub16, memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp]; bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [resWalkXB, resWalkCB, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨?_, hwf, har, hname, hl0, hl1, hdt, hlim, ?_⟩
    · rw [hbx]; exact rd_unit64 hfld (by omega)
    · rw [hsp]; bv_omega
  case hacc =>
    simp only [resWalkXB, resWalkCB, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨h15 ▸ hwB, h14 ▸ hrS, ?_⟩
    rw [hsp, hsub16]; exact hstk16
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp, hsub16]
    exact hstk16.guard (by have := hstk16.1; omega)
  case hend =>
    intro ra' a' s' hends hm'
    have hg := GiveUpAt.trans (t := t) hends.1 h14 h15 hkept
    exact Runs.done (Or.inl (rw_end hg.1 hends.2 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2 (any_absorb (any_absorb hm'))))
  case hret =>
    intro s' _
    refine wpS_open1 (fun r hφ => ?_)
    obtain ⟨b1, vis1, ws1⟩ := r
    obtain ⟨hres, hrax, har1, hfw1⟩ := hφ
    have hrax' : s'.regs.rax.toBitVec = (if b1 then 1#64 else 0#64) := hrax
    clear hrax
    have hres' : crGo { x.st with res := {} } x.V x.lN x.lS {} ty x.vis = some (b1, vis1) := hres
    have har1' : ArenaOK2 { x.st with res := vis1 } ws1 := har1
    have hfw1' : FreshW x.st x.us ws1 := hfw1
    have hrw : crGo { x.st with res := {} } x.V x.lN x.lS {} x.h x.vis =
        seqW (some (b1, vis1)) fun vis => some (true, vis.insert x.h) := by
      rw [crGo_fvar (st := { x.st with res := {} }) hnv hv hty, hres']
    clear hres har1 hfw1
    cases b1 <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hrax'
    · xrun hk
      · xcut (Cut.no vis1 ws1)
        · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, rfl, hkept⟩, ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, hrw, har1', hfw1'⟩
        simp only [ArmMem, rwCells] at hm ⊢
        rw [hsp, hsub16'] at hm
        rw [← h14, ← h15]
        xsep hm
      · rename_i hz
        rw [hrax'] at hz
        exact absurd hz (by decide)
    · xrun hk
      · rename_i hz
        rw [hrax'] at hz
        exact absurd hz (by decide)
      · xcut (Cut.mark vis1 ws1)
        · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, rfl, hkept⟩, ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, hrw, har1', hfw1'⟩
        simp only [ArmMem, rwCells] at hm ⊢
        rw [hsp, hsub16'] at hm
        rw [← h14, ← h15]
        xsep hm

/-- **`res_walk__two`'s region** (tags 5, 6, 7): the first child `f` (unit `h + 1`); its F_NRES bit clear (`f` in
the R set): its answer is true with nothing changed (`crGo`'s first line), on to `res_walk__k1`; set: `callq
res_walk_set` (the induction hypothesis `hihS`), false: `res_walk__no`, true: `res_walk__k1`. -/
theorem r_two {k : Nat} (hk : XInfixAt rwCode k) (n : Nat)
    (hihS : ∀ m, m < n → (resWalkSetXB m).Meets 0 (Kraken.Labels.label! "res_walk_set"))
    (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Nat) :
    (cuts n x R ra t).Region ((resWalkXB n).Outcome 0 x R ra t) (Cut.two f a) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩,
    ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, ⟨v, hv, hbin⟩, hf, ha, hdf', hda, hfld1, hfld2⟩ := hpre
  simp only [ArmMem, rwCells] at hmem ⊢
  rw [← h14, ← h15]
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  have hw3 : 3 ≤ ent.node.units := by
    rw [hentv]; rcases hbin with rfl | rfl | rfl <;> simp [Node.units, Node.small]
  try simp only [Handle] at hf ha
  obtain ⟨hs1, hs2⟩ := hwf.span x.h ent hent
  have hlen : x.us.length = x.st.cap := har.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  simp only [Handle] at hs1 hs2
  have hB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := h15 ▸ RdOK.of_wr hwB
  have hh : x.h + 3 ≤ x.us.length := by simp only [Handle]; omega
  have hh32 : x.h < 2 ^ 32 := by simp only [Handle]; omega
  simp only [Handle] at hh hh32
  have hr16 : 16 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsub16 : t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 := by bv_omega
  have hsub16' : t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - 16#64 := by bv_omega
  have hstk16 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) := hstk.below (by omega)
  have hrwX : crGo { x.st with res := {} } x.V x.lN x.lS {} x.h x.vis =
      seqW (crGo { x.st with res := {} } x.V x.lN x.lS {} f x.vis) fun vis =>
        seqW (crGo { x.st with res := {} } x.V x.lN x.lS {} a vis) fun vis => some (true, vis.insert x.h) :=
    crGo_bin (st := { x.st with res := {} }) hnv hv hbin hf ha
  obtain ⟨vf, hvf⟩ := viewE_of_decodeE hdf'
  obtain ⟨entf, hentf, _⟩ := nodes_of_viewE hvf
  obtain ⟨hhdrf, _⟩ := har.node f entf hentf
  have hix1 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hbx]; exact rd_unit64 hfld1 (by omega)
  have hb1 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat < x.us.length := by
    rw [hix1]; omega
  have hbit1 : (x.us.getD (BitVec.setWidth 64 (x.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat 0#32 &&&
      1024#32 = 0#32) ↔ x.vis.contains f = true := by
    rw [hix1]; exact nres_clear2 hhdrf
  xrun hk
  ·
    rename_i hz
    xcut (Cut.k1 f a x.vis x.us)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩,
        ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, ⟨v, hv, hbin⟩, hf, ha, hda,
        hfld2, crGo_vis (hbit1.1 hz), har, FreshW.refl _ _⟩
    · simp only [ArmMem, rwCells] at hm ⊢
      rw [← h14, ← h15]
      xsep hm
  ·
    rename_i hz
    have hnvf : x.vis.contains f = false := by
      cases hc : x.vis.contains f
      · rfl
      · exact absurd (hbit1.2 hc) (beq_eq_false_iff_ne.mp hz)
    xcallHe (hihS t.regs.rsp.toBitVec.toNat hn) with ({ x with h := f } : RArgs) (frame := F1)
    case hd => omega
    case hmem =>
      simp only [resWalkSetXB, resWalkXB, resWalkCB, rwCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      simp only [hsp, hsub16, hsub16', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; bv_omega
    case hdf => exact hdf
    case hargs =>
      simp only [resWalkSetXB, resWalkXB, resWalkCB, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨?_, hwf, har, hname, hl0, hl1, hdf', hlim, ?_⟩, hnvf⟩
      · rw [hbx]; exact rd_unit64 hfld1 (by omega)
      · rw [hsp]; bv_omega
    case hacc =>
      simp only [resWalkSetXB, resWalkXB, resWalkCB, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨h15 ▸ hwB, h14 ▸ hrS, ?_⟩
      rw [hsp, hsub16]; exact hstk16
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp, hsub16]
      exact hstk16.guard (by have := hstk16.1; omega)
    case hend =>
      intro ra' a' s' hends hm'
      have hgu := GiveUpAt.trans (t := t) hends.1 h14 h15 hkept
      exact Runs.done (Or.inl (rw_end hgu.1 hends.2 hgu.2.1 hgu.2.2.1 hgu.2.2.2.1 hgu.2.2.2.2
        (any_absorb (any_absorb hm'))))
    case hret =>
      intro s1 _
      refine wpS_open1 (fun r hφ => ?_)
      obtain ⟨b1, vis1, ws1⟩ := r
      obtain ⟨hres, hrax, har1, hfw1⟩ := hφ
      have hrax1 : s1.regs.rax.toBitVec = (if b1 then 1#64 else 0#64) := hrax
      clear hrax
      have hres1' : crGo { x.st with res := {} } x.V x.lN x.lS {} f x.vis = some (b1, vis1) := hres
      have har1' : ArenaOK2 { x.st with res := vis1 } ws1 := har1
      have hfw1' : FreshW x.st x.us ws1 := hfw1
      clear hres har1 hfw1
      cases b1 <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hrax1
      · xrun hk
        · xcut (Cut.no vis1 ws1)
          · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, rfl, hkept⟩, ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, by unfold RwRes; simp only [hrwX, hres1', seqW_false, seqW_true], har1', hfw1'⟩
          simp only [ArmMem, rwCells] at hm ⊢
          simp only [hsp, hsub16'] at hm
          rw [← h14, ← h15]
          xsep hm
        · rename_i hz
          rw [hrax1] at hz
          exact absurd hz (by decide)
      · have hkeep1a : ws1.getD (x.h + 2) 0#32 = x.us.getD (x.h + 2) 0#32 :=
          hfw1'.keep hwf hent (by simp only [Handle]; omega) (by simp only [Handle] at hs2 ⊢; omega)
        xrun hk
        · rename_i hz
          rw [hrax1] at hz
          exact absurd hz (by decide)
        · xcut (Cut.k1 f a vis1 ws1)
          · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, rfl, hkept⟩,
              ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, ⟨v, hv, hbin⟩, hf, ha,
              hda, hkeep1a.trans hfld2, hres1', har1', hfw1'⟩
          simp only [ArmMem, rwCells] at hm ⊢
          simp only [hsp, hsub16'] at hm
          rw [← h14, ← h15]
          xsep hm

/-- **`res_walk__k1`'s region**: the second child `a` (unit `h + 2`) of a 12-byte node, the first child having
answered true with the R set `vis1` and the units `ws1`; its F_NRES bit clear: its answer is true, on to
`res_walk__mark`; set: `callq res_walk_set`, false: `res_walk__no`, true: `res_walk__mark`. -/
theorem r_k1 {k : Nat} (hk : XInfixAt rwCode k) (n : Nat)
    (hihS : ∀ m, m < n → (resWalkSetXB m).Meets 0 (Kraken.Labels.label! "res_walk_set"))
    (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Nat) (vis1 : HSet)
    (ws1 : List (BitVec 32)) :
    (cuts n x R ra t).Region ((resWalkXB n).Outcome 0 x R ra t) (Cut.k1 f a vis1 ws1) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩,
    ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, ⟨v, hv, hbin⟩, hf, ha, hda, hfld2,
    hres1', har1', hfw1'⟩ := hpre
  simp only [ArmMem, rwCells] at hmem ⊢
  rw [← h14, ← h15]
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  have hw3 : 3 ≤ ent.node.units := by
    rw [hentv]; rcases hbin with rfl | rfl | rfl <;> simp [Node.units, Node.small]
  try simp only [Handle] at hf ha
  obtain ⟨hs1, hs2⟩ := hwf.span x.h ent hent
  have hlen : x.us.length = x.st.cap := har.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  simp only [Handle] at hs1 hs2
  have hr16 : 16 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsub16 : t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 := by bv_omega
  have hsub16' : t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - 16#64 := by bv_omega
  have hstk16 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) := hstk.below (by omega)
  have hrwX : crGo { x.st with res := {} } x.V x.lN x.lS {} x.h x.vis =
      seqW (crGo { x.st with res := {} } x.V x.lN x.lS {} f x.vis) fun vis =>
        seqW (crGo { x.st with res := {} } x.V x.lN x.lS {} a vis) fun vis => some (true, vis.insert x.h) :=
    crGo_bin (st := { x.st with res := {} }) hnv hv hbin hf ha
  have hname1 : NameOK x.st x.V ws1 := hname.fresh hfw1' hwf
  have hwB1 : WrOK t.regs.r15.toBitVec (4 * ws1.length) := by rw [hfw1'.1]; exact hwB
  have hB1 : RdOK s.regs.r15.toBitVec (4 * ws1.length) := h15 ▸ RdOK.of_wr hwB1
  have hh1 : x.h + 3 ≤ ws1.length := by rw [hfw1'.1]; simp only [Handle] at hs2 ⊢; omega
  have hh32 : x.h < 2 ^ 32 := by simp only [Handle]; omega
  simp only [Handle] at hh1 hh32
  obtain ⟨va, hva⟩ := viewE_of_decodeE hda
  obtain ⟨enta, henta, _⟩ := nodes_of_viewE hva
  obtain ⟨hhdra, _⟩ := har1'.node a enta henta
  have hlen1 : ws1.length = x.st.cap := har1'.len
  have hix2 : (BitVec.setWidth 64 (ws1.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = a := by
    rw [hbx]; exact rd_unit64 hfld2 (by omega)
  have hb2 : (BitVec.setWidth 64 (ws1.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat < ws1.length := by
    rw [hix2]; omega
  have hbit2 : (ws1.getD (BitVec.setWidth 64 (ws1.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 &&&
      1024#32 = 0#32) ↔ vis1.contains a = true := by
    rw [hix2]; exact nres_clear2 hhdra
  xrun hk
  ·
    rename_i hz
    xcut (Cut.mark vis1 ws1)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩,
        ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩,
        by unfold RwRes; simp only [hrwX, hres1', seqW_true, crGo_vis (hbit2.1 hz)], har1', hfw1'⟩
    · simp only [ArmMem, rwCells] at hm ⊢
      rw [← h14, ← h15]
      xsep hm
  ·
    rename_i hz
    have hnva : vis1.contains a = false := by
      cases hc : vis1.contains a
      · rfl
      · exact absurd (hbit2.2 hc) (beq_eq_false_iff_ne.mp hz)
    xcallHe (hihS t.regs.rsp.toBitVec.toNat hn) with ({ x with h := a, vis := vis1, us := ws1 } : RArgs) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [resWalkSetXB, resWalkXB, resWalkCB, rwCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      simp only [hsp, hsub16, hsub16', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; bv_omega
    case hdf => exact hdf
    case hargs =>
      simp only [resWalkSetXB, resWalkXB, resWalkCB, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨?_, hwf, har1', hname1, hl0, hl1, hda, hlim, ?_⟩, hnva⟩
      · rw [hbx]; exact rd_unit64 hfld2 (by omega)
      · rw [hsp]; bv_omega
    case hacc =>
      simp only [resWalkSetXB, resWalkXB, resWalkCB, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨h15 ▸ hwB1, h14 ▸ hrS, ?_⟩
      rw [hsp, hsub16]; exact hstk16
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp, hsub16]
      exact hstk16.guard (by have := hstk16.1; omega)
    case hend =>
      intro ra' a' s' hends hm'
      have hgu := GiveUpAt.trans (t := t) hends.1 h14 h15 hkept
      exact Runs.done (Or.inl (rw_end hgu.1 hends.2 hgu.2.1 hgu.2.2.1 hgu.2.2.2.1 hgu.2.2.2.2
        (any_absorb (any_absorb hm'))))
    case hret =>
      intro s2 _
      refine wpS_open1 (fun r hφ => ?_)
      obtain ⟨b2, vis2, ws2⟩ := r
      obtain ⟨hres, hrax, har2, hfw2⟩ := hφ
      have hrax2 : s2.regs.rax.toBitVec = (if b2 then 1#64 else 0#64) := hrax
      clear hrax
      have hres2' : crGo { x.st with res := {} } x.V x.lN x.lS {} a vis1 = some (b2, vis2) := hres
      have har2' : ArenaOK2 { x.st with res := vis2 } ws2 := har2
      have hfw2' : FreshW x.st x.us ws2 := FreshW.trans hfw1' hfw2
      clear hres har2 hfw2
      cases b2 <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hrax2
      · xrun hk
        · xcut (Cut.no vis2 ws2)
          · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, rfl, hkept⟩, ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, by unfold RwRes; simp only [hrwX, hres1', seqW_true, hres2', seqW_false, seqW_true], har2', hfw2'⟩
          simp only [ArmMem, rwCells] at hm ⊢
          simp only [hsp, hsub16'] at hm
          rw [← h14, ← h15]
          xsep hm
        · rename_i hz
          rw [hrax2] at hz
          exact absurd hz (by decide)
      · xrun hk
        · rename_i hz
          rw [hrax2] at hz
          exact absurd hz (by decide)
        · xcut (Cut.mark vis2 ws2)
          · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, rfl, hkept⟩, ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, by unfold RwRes; simp only [hrwX, hres1', seqW_true, hres2', seqW_false, seqW_true], har2', hfw2'⟩
          simp only [ArmMem, rwCells] at hm ⊢
          simp only [hsp, hsub16'] at hm
          rw [← h14, ← h15]
          xsep hm

set_option maxHeartbeats 1000000 in
theorem r_let {k : Nat} (hk : XInfixAt rwCode k) (n : Nat)
    (hih : ∀ m, m < n → (resWalkXB m).Meets 0 (Kraken.Labels.label! "res_walk"))
    (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (ty w b : Nat) :
    (cuts n x R ra t).Region ((resWalkXB n).Outcome 0 x R ra t) (Cut.lt ty w b) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩,
    ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, hv, h1, h2, h3, d1, d2, d3, hfldT, hfldW, hfldB⟩ := hpre
  simp only [ArmMem, rwCells] at hmem ⊢
  rw [← h14, ← h15]
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  have hw3 : 8 ≤ ent.node.units := by rw [hentv]; simp [Node.units, Node.small, Node.words]
  try simp only [Handle] at h1 h2 h3
  obtain ⟨hs1, hs2⟩ := hwf.span x.h ent hent
  have hlen : x.us.length = x.st.cap := har.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  simp only [Handle] at hs1 hs2
  have hB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := h15 ▸ RdOK.of_wr hwB
  have hh : x.h + 3 ≤ x.us.length := by simp only [Handle]; omega
  have hh32 : x.h < 2 ^ 32 := by simp only [Handle]; omega
  simp only [Handle] at hh hh32
  have hr16 : 16 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsub16 : t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 := by bv_omega
  have hsub16' : t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - 16#64 := by bv_omega
  have hstk16 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) := hstk.below (by omega)
  have hrwX : crGo { x.st with res := {} } x.V x.lN x.lS {} x.h x.vis =
      seqW (crGo { x.st with res := {} } x.V x.lN x.lS {} ty x.vis) fun vis =>
        seqW (crGo { x.st with res := {} } x.V x.lN x.lS {} w vis) fun vis =>
          seqW (crGo { x.st with res := {} } x.V x.lN x.lS {} b vis) fun vis => some (true, vis.insert x.h) :=
    crGo_let (st := { x.st with res := {} }) hnv hv h1 h2 h3
  xrun hk
  xcallHe (hih t.regs.rsp.toBitVec.toNat hn) with ({ x with h := ty } : RArgs) (frame := F1)
  case hd => omega
  case hmem =>
    simp only [resWalkXB, resWalkCB, rwCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    simp only [hsp, hsub16, hsub16', memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp]; bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [resWalkXB, resWalkCB, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨?_, hwf, har, hname, hl0, hl1, d1, hlim, ?_⟩
    · rw [hbx]; exact rd_unit64 hfldT (by omega)
    · rw [hsp]; bv_omega
  case hacc =>
    simp only [resWalkXB, resWalkCB, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨h15 ▸ hwB, h14 ▸ hrS, ?_⟩
    rw [hsp, hsub16]; exact hstk16
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp, hsub16]
    exact hstk16.guard (by have := hstk16.1; omega)
  case hend =>
    intro ra' a' s' hends hm'
    have hgu := GiveUpAt.trans (t := t) hends.1 h14 h15 hkept
    exact Runs.done (Or.inl (rw_end hgu.1 hends.2 hgu.2.1 hgu.2.2.1 hgu.2.2.2.1 hgu.2.2.2.2
      (any_absorb (any_absorb hm'))))
  case hret =>
    intro s1 _
    refine wpS_open1 (fun r hφ => ?_)
    obtain ⟨b1, vis1, ws1⟩ := r
    obtain ⟨hres, hrax, har1, hfw1⟩ := hφ
    have hrax1 : s1.regs.rax.toBitVec = (if b1 then 1#64 else 0#64) := hrax
    clear hrax
    have hres1' : crGo { x.st with res := {} } x.V x.lN x.lS {} ty x.vis = some (b1, vis1) := hres
    have har1' : ArenaOK2 { x.st with res := vis1 } ws1 := har1
    have hfw1' : FreshW x.st x.us ws1 := hfw1
    clear hres har1 hfw1
    cases b1 <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hrax1
    · xrun hk
      · xcut (Cut.no vis1 ws1)
        · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, rfl, hkept⟩, ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, by unfold RwRes; simp only [hrwX, hres1', seqW_false, seqW_true], har1', hfw1'⟩
        simp only [ArmMem, rwCells] at hm ⊢
        simp only [hsp, hsub16'] at hm
        rw [← h14, ← h15]
        xsep hm
      · rename_i hz
        rw [hrax1] at hz
        exact absurd hz (by decide)
    · have hname1 : NameOK x.st x.V ws1 := hname.fresh hfw1' hwf
      have hwB1 : WrOK t.regs.r15.toBitVec (4 * ws1.length) := by rw [hfw1'.1]; exact hwB
      have hB1 : RdOK s.regs.r15.toBitVec (4 * ws1.length) := h15 ▸ RdOK.of_wr hwB1
      have hh1 : x.h + 8 ≤ ws1.length := by rw [hfw1'.1]; simp only [Handle] at hs2 ⊢; omega
      simp only [Handle] at hh1
      have hkeep1a : ws1.getD (x.h + 3) 0#32 = x.us.getD (x.h + 3) 0#32 :=
        hfw1'.keep hwf hent (by simp only [Handle]; omega) (by simp only [Handle] at hs2 ⊢; omega)
      xrun hk
      · rename_i hz
        rw [hrax1] at hz
        exact absurd hz (by decide)
      · simp only [rwCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcallHe (hih t.regs.rsp.toBitVec.toNat hn) with ({ x with h := w, vis := vis1, us := ws1 } : RArgs) (frame := F2)
        case hd => omega
        case hmem =>
          simp only [resWalkXB, resWalkCB, rwCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          simp only [hsp, hsub16, hsub16', memRegion_zero, SepProp.emp_sepConj]
          xent
        case hal =>
          show s.regs.rsp.toBitVec.toNat % 16 = 0
          rw [hsp]; bv_omega
        case hdf => rfl
        case hargs =>
          simp only [resWalkXB, resWalkCB, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨?_, hwf, har1', hname1, hl0, hl1, d2, hlim, ?_⟩
          · rw [hbx]; exact rd_unit64' hkeep1a hfldW (by omega)
          · rw [hsp]; bv_omega
        case hacc =>
          simp only [resWalkXB, resWalkCB, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨h15 ▸ hwB1, h14 ▸ hrS, ?_⟩
          rw [hsp, hsub16]; exact hstk16
        case hstk =>
          simp only [Reg64s.get64]
          rw [hsp, hsub16]
          exact hstk16.guard (by have := hstk16.1; omega)
        case hend =>
          intro ra' a' s' hends hm'
          have hgu := GiveUpAt.trans (t := t) hends.1 h14 h15 hkept
          exact Runs.done (Or.inl (rw_end hgu.1 hends.2 hgu.2.1 hgu.2.2.1 hgu.2.2.2.1 hgu.2.2.2.2
            (any_absorb (any_absorb hm'))))
        case hret =>
          intro s2 _
          refine wpS_open1 (fun r hφ => ?_)
          obtain ⟨b2, vis2, ws2⟩ := r
          obtain ⟨hres, hrax, har2, hfw2⟩ := hφ
          have hrax2 : s2.regs.rax.toBitVec = (if b2 then 1#64 else 0#64) := hrax
          clear hrax
          have hres2' : crGo { x.st with res := {} } x.V x.lN x.lS {} w vis1 = some (b2, vis2) := hres
          have har2' : ArenaOK2 { x.st with res := vis2 } ws2 := har2
          have hfw2' : FreshW x.st x.us ws2 := FreshW.trans hfw1' hfw2
          clear hres har2 hfw2
          cases b2 <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hrax2
          · xrun hk
            · xcut (Cut.no vis2 ws2)
              · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, rfl, hkept⟩, ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, by unfold RwRes; simp only [hrwX, hres1', seqW_true, hres2', seqW_false, seqW_true], har2', hfw2'⟩
              simp only [ArmMem, rwCells] at hm ⊢
              simp only [hsp, hsub16'] at hm
              rw [← h14, ← h15]
              xsep hm
            · rename_i hz
              rw [hrax2] at hz
              exact absurd hz (by decide)
          · have hname2 : NameOK x.st x.V ws2 := hname.fresh hfw2' hwf
            have hwB2 : WrOK t.regs.r15.toBitVec (4 * ws2.length) := by rw [hfw2'.1]; exact hwB
            have hB2 : RdOK s.regs.r15.toBitVec (4 * ws2.length) := h15 ▸ RdOK.of_wr hwB2
            have hh2 : x.h + 8 ≤ ws2.length := by rw [hfw2'.1]; simp only [Handle] at hs2 ⊢; omega
            simp only [Handle] at hh2
            have hkeep2b : ws2.getD (x.h + 6) 0#32 = x.us.getD (x.h + 6) 0#32 :=
              hfw2'.keep hwf hent (by simp only [Handle]; omega) (by simp only [Handle] at hs2 ⊢; omega)
            xrun hk
            · rename_i hz
              rw [hrax2] at hz
              exact absurd hz (by decide)
            · simp only [rwCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
              xrun hk
              xcallHe (hih t.regs.rsp.toBitVec.toNat hn) with ({ x with h := b, vis := vis2, us := ws2 } : RArgs) (frame := F3)
              case hd => omega
              case hmem =>
                simp only [resWalkXB, resWalkCB, rwCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
                simp only [hsp, hsub16, hsub16', memRegion_zero, SepProp.emp_sepConj]
                xent
              case hal =>
                show s.regs.rsp.toBitVec.toNat % 16 = 0
                rw [hsp]; bv_omega
              case hdf => rfl
              case hargs =>
                simp only [resWalkXB, resWalkCB, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
                refine ⟨?_, hwf, har2', hname2, hl0, hl1, d3, hlim, ?_⟩
                · rw [hbx]; exact rd_unit64' hkeep2b hfldB (by omega)
                · rw [hsp]; bv_omega
              case hacc =>
                simp only [resWalkXB, resWalkCB, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
                refine ⟨h15 ▸ hwB2, h14 ▸ hrS, ?_⟩
                rw [hsp, hsub16]; exact hstk16
              case hstk =>
                simp only [Reg64s.get64]
                rw [hsp, hsub16]
                exact hstk16.guard (by have := hstk16.1; omega)
              case hend =>
                intro ra' a' s' hends hm'
                have hgu := GiveUpAt.trans (t := t) hends.1 h14 h15 hkept
                exact Runs.done (Or.inl (rw_end hgu.1 hends.2 hgu.2.1 hgu.2.2.1 hgu.2.2.2.1 hgu.2.2.2.2
                  (any_absorb (any_absorb hm'))))
              case hret =>
                intro s3 _
                refine wpS_open1 (fun r hφ => ?_)
                obtain ⟨b3, vis3, ws3⟩ := r
                obtain ⟨hres, hrax, har3, hfw3⟩ := hφ
                have hrax3 : s3.regs.rax.toBitVec = (if b3 then 1#64 else 0#64) := hrax
                clear hrax
                have hres3' : crGo { x.st with res := {} } x.V x.lN x.lS {} b vis2 = some (b3, vis3) := hres
                have har3' : ArenaOK2 { x.st with res := vis3 } ws3 := har3
                have hfw3' : FreshW x.st x.us ws3 := FreshW.trans hfw2' hfw3
                clear hres har3 hfw3
                cases b3 <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hrax3
                · xrun hk
                  · xcut (Cut.no vis3 ws3)
                    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, rfl, hkept⟩, ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, by unfold RwRes; simp only [hrwX, hres1', seqW_true, hres2', seqW_true, hres3', seqW_false, seqW_true], har3', hfw3'⟩
                    simp only [ArmMem, rwCells] at hm ⊢
                    simp only [hsp, hsub16'] at hm
                    rw [← h14, ← h15]
                    xsep hm
                  · rename_i hz
                    rw [hrax3] at hz
                    exact absurd hz (by decide)
                · xrun hk
                  · rename_i hz
                    rw [hrax3] at hz
                    exact absurd hz (by decide)
                  · xcut (Cut.mark vis3 ws3)
                    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, rfl, hkept⟩, ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, by unfold RwRes; simp only [hrwX, hres1', seqW_true, hres2', seqW_true, hres3', seqW_false, seqW_true], har3', hfw3'⟩
                    simp only [ArmMem, rwCells] at hm ⊢
                    simp only [hsp, hsub16'] at hm
                    rw [← h14, ← h15]
                    xsep hm

theorem r_proj {k : Nat} (hk : XInfixAt rwCode k) (n : Nat)
    (hih : ∀ m, m < n → (resWalkXB m).Meets 0 (Kraken.Labels.label! "res_walk"))
    (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (sn i e : Nat) :
    (cuts n x R ra t).Region ((resWalkXB n).Outcome 0 x R ra t) (Cut.proj sn i e) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩,
    ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, hv, he, hsn, hdn, hde, hfldS, hfldE⟩ := hpre
  simp only [ArmMem, rwCells] at hmem ⊢
  rw [← h14, ← h15]
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  have hw3 : 8 ≤ ent.node.units := by rw [hentv]; simp [Node.units, Node.small, Node.words]
  obtain ⟨hs1, hs2⟩ := hwf.span x.h ent hent
  obtain ⟨ec, hec, hwc⟩ := name_units hdn
  obtain ⟨hc1, hc2⟩ := hwf.span sn ec hec
  have hlen : x.us.length = x.st.cap := har.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  simp only [Handle] at hs1 hs2 hc1 hc2
  have hB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := h15 ▸ RdOK.of_wr hwB
  have hh : x.h + 3 ≤ x.us.length := by simp only [Handle]; omega
  have hh32 : x.h < 2 ^ 32 := by simp only [Handle]; omega
  have hcw : sn + 5 < x.us.length := by omega
  simp only [Handle] at hh hh32
  have hcr : (BitVec.setWidth 64 (x.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = sn := by
    rw [hbx]; exact rd_unit64 hfldS (by omega)
  have hr16 : 16 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsub16 : t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 := by bv_omega
  have hsub16' : t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - 16#64 := by bv_omega
  have hstk16 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) := hstk.below (by omega)
  have hrwP := crGo_proj (st := { x.st with res := {} }) (V := x.V) (lN := x.lN) (lS := x.lS) hnv hv he
  have hN := hname sn hdn
  xrun hk
  · rename_i hz
    rw [hcr] at hz
    have hF : (x.V.findV { x.st with res := {} } sn).isSome = false := by
      cases hb : (x.V.findV x.st sn).isSome
      · exact hb
      · exact absurd ((unit_zero_iff x.us (sn + 4)).mp hz) (hN.mpr hb)
    xcut (Cut.no x.vis x.us)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, by unfold RwRes; rw [hrwP, hF]; rfl, har, FreshW.refl _ _⟩
    · simp only [ArmMem, rwCells]; rw [← h14, ← h15]; xsep hm
  · rename_i hz
    rw [hcr] at hz
    have hF : (x.V.findV { x.st with res := {} } sn).isSome = true :=
      hN.mp (fun h0 => (beq_eq_false_iff_ne.mp hz) ((unit_zero_iff x.us (sn + 4)).mpr h0))
    have hrwX : crGo { x.st with res := {} } x.V x.lN x.lS {} x.h x.vis =
        seqW (crGo { x.st with res := {} } x.V x.lN x.lS {} e x.vis) fun vis => some (true, vis.insert x.h) := by
      rw [hrwP, hF]; rfl
    xcallHe (hih t.regs.rsp.toBitVec.toNat hn) with ({ x with h := e } : RArgs) (frame := F1)
    case hd => omega
    case hmem =>
      simp only [resWalkXB, resWalkCB, rwCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      simp only [hsp, hsub16, hsub16', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; bv_omega
    case hdf => exact hdf
    case hargs =>
      simp only [resWalkXB, resWalkCB, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨?_, hwf, har, hname, hl0, hl1, hde, hlim, ?_⟩
      · rw [hbx]; exact rd_unit64 hfldE (by omega)
      · rw [hsp]; bv_omega
    case hacc =>
      simp only [resWalkXB, resWalkCB, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨h15 ▸ hwB, h14 ▸ hrS, ?_⟩
      rw [hsp, hsub16]; exact hstk16
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp, hsub16]
      exact hstk16.guard (by have := hstk16.1; omega)
    case hend =>
      intro ra' a' s' hends hm'
      have hgu := GiveUpAt.trans (t := t) hends.1 h14 h15 hkept
      exact Runs.done (Or.inl (rw_end hgu.1 hends.2 hgu.2.1 hgu.2.2.1 hgu.2.2.2.1 hgu.2.2.2.2
        (any_absorb (any_absorb hm'))))
    case hret =>
      intro s1 _
      refine wpS_open1 (fun r hφ => ?_)
      obtain ⟨b1, vis1, ws1⟩ := r
      obtain ⟨hres, hrax, har1, hfw1⟩ := hφ
      have hrax1 : s1.regs.rax.toBitVec = (if b1 then 1#64 else 0#64) := hrax
      clear hrax
      have hres1' : crGo { x.st with res := {} } x.V x.lN x.lS {} e x.vis = some (b1, vis1) := hres
      have har1' : ArenaOK2 { x.st with res := vis1 } ws1 := har1
      have hfw1' : FreshW x.st x.us ws1 := hfw1
      clear hres har1 hfw1
      cases b1 <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hrax1
      · xrun hk
        · xcut (Cut.no vis1 ws1)
          · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, rfl, hkept⟩, ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, by unfold RwRes; simp only [hrwX, hres1', seqW_false, seqW_true], har1', hfw1'⟩
          simp only [ArmMem, rwCells] at hm ⊢
          simp only [hsp, hsub16'] at hm
          rw [← h14, ← h15]
          xsep hm
        · rename_i hz
          rw [hrax1] at hz
          exact absurd hz (by decide)
      · xrun hk
        · rename_i hz
          rw [hrax1] at hz
          exact absurd hz (by decide)
        · xcut (Cut.mark vis1 ws1)
          · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, rfl, hkept⟩, ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, by unfold RwRes; simp only [hrwX, hres1', seqW_false, seqW_true], har1', hfw1'⟩
          simp only [ArmMem, rwCells] at hm ⊢
          simp only [hsp, hsub16'] at hm
          rw [← h14, ← h15]
          xsep hm

end ConLecheX86.F2.Prove.Kept.Fresh.X
