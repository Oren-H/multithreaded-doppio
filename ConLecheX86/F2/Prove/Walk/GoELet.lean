import ConLecheX86.F2.Prove.Walk.GoECuts
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoE
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.GoM

variable [XHost]

set_option maxHeartbeats 8000000 in
/-- **The region `letE`**: the type. -/
theorem r_letE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_e k) {V : Tables2}
    {dm dd : Nat} (ih : GoEBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goEC V dm dd).args x t.noMem) (hacc : (goEC V dm dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (ty v b : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.letE ty v b) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp⟩, hv⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpE, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpE hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨c, hcI⟩ : ∃ c, c = GoM.St.init x := ⟨_, rfl⟩
  rw [← hcI]
  have hc : GoM.StOK x t.regs.r14.toBitVec c := by rw [hcI]; exact StOK.initE hargs hva
  have hcs : c.st = x.st := by rw [hcI]; rfl
  obtain ⟨hty, hwv, hbb, ⟨et, het⟩, ⟨ev, hev⟩, ⟨eb, heb⟩⟩ := GoM.kids_letE hdec hv
  have hch32 : ty < 2 ^ 32 := handle_lt32 hok.wf het
  have hv32 : v < 2 ^ 32 := handle_lt32 hok.wf hev
  have hdecw : c.st.decodeE ty = some et := decodeE_ext hc.ext het
  have hdecc := decodeE_ext hc.ext hdec
  obtain ⟨vv, hvv, -, hfl, hspan⟩ := GoM.node_at hc.ok hdecc
  rw [hc.ext.viewE? hv] at hvv
  cases hvv
  rw [show (Node.e (.letE ty v b)).units = 8 from rfl] at hspan
  obtain ⟨hul, -⟩ := GoP.pack_units hfl.1 hch32 hv32
  have hu' : c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 ty := by rw [hbx]; exact hul
  have hhi : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = ty :=
    GoP.kid_val hu' hch32
  have hww : ty + 3 ≤ c.img.us.length := (MkApp.kid_facts2 hc.ok (by rw [hdecw]; rfl)).2.1
  have hwj : s.regs.rbx.toBitVec.toNat + 2 < c.img.us.length := by rw [hbx]; lia
  have hfw : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat <
      c.img.us.length := by rw [hhi]; lia
  have hdecw' : c.st.decodeE (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat =
      some et := by rw [hhi]; exact hdecw
  have hsac := hsa.of_grow hc.grow
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsac.1
  have hwB : RdOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsac.2.1
  have hbpS : s.regs.rbp.toBitVec.toNat = satLbr := by rw [hbp]; exact hbpE
  simp only [GoM.frame5, GoM.cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15]
  xrun hk
  ·
    have hct : lbrCut c.st ty satLbr = true := by
      refine GoM.cut_of_ne hc.ok hdecw ?_
      rw [← hhi]
      exact rng_ne (by assumption)
    have hen2 : GoM.Enter x ty t.regs.rbp.toBitVec.toNat c.st ty c.st := by rw [hbpE]; exact enter_cut hct
    xcut (.letT v b c ty)
    · exact ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp⟩, hhi, ⟨ty, hv, by rw [← hcs]; exact hen2⟩, by rw [hdecw]; rfl, hc⟩
    · rw [h14, h15] at hm
      simp only [GoM.frame5, GoM.cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hnc : lbrCut c.st ty satLbr = false := by
      refine GoM.nocut_of_eq hc.ok hdecw ?_
      rw [← hhi]
      exact rng_eq (by assumption)
    refine GoM.kid_callE (x := x) (c := c) (E := et) (cw := x.c48)
      (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ GoM.keyOf x t) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ GoM.slotAddr x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        R)
      ih (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [GoM.cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      rw [hsp]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine GoM.kid_argsEE hargs hc (hc.noLPE hargs hv (Or.inl rfl) het hdecw) ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact hch32
      · exact hdecw'
      · exact hbp
      · show lbrCut c.st (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat satLbr = false
        rw [hhi]; exact hnc
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact GoM.kid_accE (dd := dd) hacc hc h14 h15
    · exact GoM.stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (GoM.go_exh (dm := dm) (h2.trans h14) (h3.trans h15) h4 (GoM.Kept.trans' hkept h5)
        (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb hm'))))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      simp only [GoM.cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k ty satLbr
          { st := c.st } = some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
        rw [← hhi, ← hbpS]; exact hrun
      obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kidE hkn hnc hdecw hrun' hok' hvok' (by rw [← h14]; exact hva')
        hgr hwl' hm' hsl'
      rw [← hbpE] at hen2
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = s2.regs.rax.toBitVec.toNat := by
        simp only [BitVec.toNat_setWidth]; lia
      xrun hk
      xcut (.letT v b ⟨st', img', vi', gen', ws'⟩ s2.regs.rax.toBitVec.toNat)
      · exact ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept⟩, hg, hbx, hbp⟩, hrax, ⟨ty, hv, by rw [← hcs]; exact hen2⟩, by rw [hE']; rfl, hc1⟩
      · rw [hsp, h14, h15] at hm
        simp only [GoM.frame5, GoM.cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm

set_option maxHeartbeats 8000000 in
/-- **The region `letT`**: the value. -/
theorem r_letT {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_e k) {V : Tables2}
    {dm dd : Nat} (ih : GoEBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goEC V dm dd).args x t.noMem) (hacc : (goEC V dm dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (v b : Nat) (c : GoM.St V)
    (ty' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.letT v b c ty') := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp⟩, hdi', ⟨ty, hv, hen⟩, hdt, hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpE, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpE hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hty, hwv, hbb, ⟨et, het⟩, ⟨ev, hev⟩, ⟨eb, heb⟩⟩ := GoM.kids_letE hdec hv
  have ht32 : ty < 2 ^ 32 := handle_lt32 hok.wf het
  have hch32 : v < 2 ^ 32 := handle_lt32 hok.wf hev
  have hty'32 : ty' < 2 ^ 32 := (MkApp.kid_facts2 hc.ok hdt).2.2
  have hdecw : c.st.decodeE v = some ev := decodeE_ext hc.ext hev
  have hdecb : c.st.decodeE b = some eb := decodeE_ext hc.ext heb
  have hdl : ¬ t.regs.rbp.toBitVec.toNat < satLbr := by rw [hbpE]; exact Nat.lt_irrefl _
  have hdecc := decodeE_ext hc.ext hdec
  obtain ⟨vv, hvv, -, hfl, hspan⟩ := GoM.node_at hc.ok hdecc
  rw [hc.ext.viewE? hv] at hvv
  cases hvv
  rw [show (Node.e (.letE ty v b)).units = 8 from rfl] at hspan
  obtain ⟨-, hul⟩ := GoP.pack_units hfl.1 ht32 hch32
  have hu' : c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 v := by rw [hbx]; exact hul
  have hhi : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = v :=
    GoP.kid_val hu' hch32
  have hww : v + 3 ≤ c.img.us.length := (MkApp.kid_facts2 hc.ok (by rw [hdecw]; rfl)).2.1
  have hwj : s.regs.rbx.toBitVec.toNat + 3 < c.img.us.length := by rw [hbx]; lia
  have hfw : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat <
      c.img.us.length := by rw [hhi]; lia
  have hdecw' : c.st.decodeE (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat =
      some ev := by rw [hhi]; exact hdecw
  have hsac := hsa.of_grow hc.grow
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsac.1
  have hwB : RdOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsac.2.1
  have hbpS : s.regs.rbp.toBitVec.toNat = satLbr := by rw [hbp]; exact hbpE
  have hr12 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = ty' := by
    simp only [BitVec.toNat_setWidth]; lia
  simp only [GoM.frame5, GoM.cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15]
  xrun hk
  ·
    have hct : lbrCut c.st v satLbr = true := by
      refine GoM.cut_of_ne hc.ok hdecw ?_
      rw [← hhi]
      exact rng_ne (by assumption)
    have hen2 : GoM.Enter x v t.regs.rbp.toBitVec.toNat c.st v c.st := by rw [hbpE]; exact enter_cut hct
    xcut (.letV b c ty' v)
    · exact ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp⟩, hr12, hhi, ⟨ty, v, hv⟩,
        fun r st4 hmk => go_letE_edge hv hty hwv hbb hdl hen hen2 hmk, hdt, by rw [hdecw]; rfl, by rw [hdecb]; rfl, hc⟩
    · rw [h14, h15] at hm
      simp only [GoM.frame5, GoM.cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hnc : lbrCut c.st v satLbr = false := by
      refine GoM.nocut_of_eq hc.ok hdecw ?_
      rw [← hhi]
      exact rng_eq (by assumption)
    refine GoM.kid_callE (x := x) (c := c) (E := ev) (cw := x.c48)
      (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ GoM.keyOf x t) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ GoM.slotAddr x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        R)
      ih (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [GoM.cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      rw [hsp]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine GoM.kid_argsEE hargs hc (hc.noLPE hargs hv (Or.inr (Or.inl rfl)) hev hdecw) ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact hch32
      · exact hdecw'
      · exact hbp
      · show lbrCut c.st (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat satLbr = false
        rw [hhi]; exact hnc
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact GoM.kid_accE (dd := dd) hacc hc h14 h15
    · exact GoM.stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (GoM.go_exh (dm := dm) (h2.trans h14) (h3.trans h15) h4 (GoM.Kept.trans' hkept h5)
        (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb hm'))))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      simp only [GoM.cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k v satLbr
          { st := c.st } = some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
        rw [← hhi, ← hbpS]; exact hrun
      obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kidE hkn hnc hdecw hrun' hok' hvok' (by rw [← h14]; exact hva')
        hgr hwl' hm' hsl'
      rw [← hbpE] at hen2
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = s2.regs.rax.toBitVec.toNat := by
        simp only [BitVec.toNat_setWidth]; lia
      xrun hk
      xcut (.letV b ⟨st', img', vi', gen', ws'⟩ ty' s2.regs.rax.toBitVec.toNat)
      · obtain ⟨E1, hE1⟩ := Option.isSome_iff_exists.1 hdt
        exact ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept⟩, hg, hbx, hbp⟩, hr12, hrax, ⟨ty, v, hv⟩,
          fun r st4 hmk => go_letE_edge hv hty hwv hbb hdl hen hen2 hmk, by rw [decodeE_ext hx2 hE1]; rfl,
          by rw [hE']; rfl, by rw [decodeE_ext hx2 hdecb]; rfl, hc1⟩
      · rw [hsp, h14, h15] at hm
        simp only [GoM.frame5, GoM.cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm

set_option maxHeartbeats 8000000 in
/-- **The region `letV`**: the maker, the body as it stands in the node. -/
theorem r_letV {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_e k) {V : Tables2}
    {dm dd : Nat} (cal : CalleesM V dm) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goEC V dm dd).args x t.noMem) (hacc : (goEC V dm dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (b : Nat) (c : GoM.St V)
    (ty' v' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.letV b c ty' v') := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp⟩, h12', hdi', ⟨ty, v, hv⟩, hcont, hdt, hdv, hdb, hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpE, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpE hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hty'32 : ty' < 2 ^ 32 := (MkApp.kid_facts2 hc.ok hdt).2.2
  have hv'32 : v' < 2 ^ 32 := (MkApp.kid_facts2 hc.ok hdv).2.2
  have hb32 : b < 2 ^ 32 := (MkApp.kid_facts2 hc.ok hdb).2.2
  have hdecc := decodeE_ext hc.ext hdec
  obtain ⟨vv, hvv, -, hfl, hspan⟩ := GoM.node_at hc.ok hdecc
  rw [hc.ext.viewE? hv] at hvv
  cases hvv
  rw [show (Node.e (.letE ty v b)).units = 8 from rfl] at hspan
  obtain ⟨hu6, -⟩ := GoP.pack_units hfl.2 hb32 (by decide)
  have hu6' : c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32 = BitVec.ofNat 32 b := by rw [hbx]; exact hu6
  have hbv : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat = b :=
    GoP.kid_val hu6' hb32
  have hw6 : s.regs.rbx.toBitVec.toNat + 6 < c.img.us.length := by rw [hbx]; lia
  have hsac := hsa.of_grow hc.grow
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsac.1
  have hwB : RdOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsac.2.1
  have hsac' := hsac
  rw [← h14, ← h15] at hsac'
  have hvac := hc.vacc
  rw [← h14] at hvac
  have hr12 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat = ty' := by
    simp only [BitVec.toNat_setWidth]; lia
  have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = v' := by
    simp only [BitVec.toNat_setWidth]; lia
  simp only [GoM.frame5, GoM.cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15]
  xrun hk
  xcallRe cal.letE with (⟨c.st, c.img, c.vi⟩ : MkArgs2 V)
  case frame =>
    exact WalkCellsM s.regs.r14.toBitVec x.toGoArgs x.gen c.ws x.c48 ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ GoM.keyOf x t) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ GoM.slotAddr x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      R
  case room => exact dd - 40
  case hroom => lia
  case hD => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, StoreCells2, HotCellsApp2, HotCells, WalkCellsM,
      WalkCells, StateCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_emp]
    rw [hsp]
    xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    exact ⟨hc.ok, hc.vok, by rw [hr12]; exact hdt, by rw [hrdi]; exact hdv, by rw [hbv]; exact hdb⟩
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    exact ⟨hsac', hvac, trivial⟩
  case hstk =>
    show StackAt dm (s.regs.rsp.toBitVec - 8)
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact StackAt.mono (GoM.stack_kid hstk (j := 48) (by lia) hdd rfl) (by lia) (by lia)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, -, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (GoM.go_exh (dm := dm) (h14'.trans h14) (h15'.trans h15) hdf' (GoM.Kept.trans' hkept hk')
      (by have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := GoM.any_absorb h0))))
  case hret =>
    intro s' _
    simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2]
    refine GoM.wpS_openMk (fun st' img' vi' hφ => ?_)
    simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hφ
    obtain ⟨hmk, hok', hvok', hva', hgr, -⟩ := hφ
    rw [hr12, hrdi, hbv] at hmk
    obtain ⟨et', het'⟩ := Option.isSome_iff_exists.1 hdt
    obtain ⟨ev', hev'⟩ := Option.isSome_iff_exists.1 hdv
    obtain ⟨eb', heb'⟩ := Option.isSome_iff_exists.1 hdb
    obtain ⟨-, hxt, -⟩ := mkLetE2_spec hc.ok.wf het' hev' heb' hmk
    have hc' := hc.maker hok' hvok' (by rw [← h14]; exact hva') hgr hxt
    xrun hk
    xcut (.out ⟨st', img', vi', c.gen, c.ws⟩ s'.regs.rax.toBitVec.toNat)
    · exact ⟨⟨hsp, h13, h14, h15, rfl, hkept⟩, hg, rfl, hcont _ _ hmk, hc'⟩
    · rw [hsp, h14, h15] at hm
      simp only [GoM.frame5, GoM.cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
      xsep hm

end ConLecheX86.F2.Prove.Walk.GoE
