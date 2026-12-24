import ConLecheX86.Hand.Prove.F5c.ILPXSort2
import ConLecheX86.Hand.Prove.F5c.ILPXCuts2
import ConLecheX86.F2.Prove.F5c.LPModelT
import ConLecheX86.Hand.Lx.ModelT
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Prove.F5c.ILPGoConst

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.F2.Prove.Store (mkConstVC mkLListVC)
open ConLecheX86.Prove.F5c (LPLists ULoc WalkCells StackCells StackFit LvOK u32Of)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 bufAt stackCells_room stackCells_split stackCells_below)
open ConLecheX86.Prove.F5c.ILPGo.Const (fr_addr limitCell_eq name_lt32 const_kids ofNat_toNat_of_lt region_w32
  exitS_carve drop_of ls_elem_dec isSomeL_ext take_set_succ w32_region buf_split buf_merge ce_rdi' wpS_rd_intro)
open ConLecheX86.Hand.Prove.F5c.ILPX.Sort (SRest storeCells_eq lvlSubstC_pre_eq lvlSubstC_post_eq ofArgs_eq ce_r15'
  ce_r14' ce_rsp' get_rsp wpS_open3 drop_to area_at lvl_lt32)

namespace ConLecheX86.Hand.Prove.F5c.ILPX.Lmiss

open ConLecheX86.Hand.Lx

open ConLecheX86.F2.Prove.F5c ConLecheX86.Hand.Prove.F5c.ILPX ConLecheX86.Hand.Lx

variable [XHost]

omit [XHost] in
/-- `Mem7` with the frame at `r` (= the entry's stack pointer `- 56`), the arena's units out of the store's cells. -/
theorem mem7_fr {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r : BitVec 64} (hr : r = t.regs.rsp.toBitVec - BitVec.ofNat 64 56) :
    Mem7 x R ra t ls w0 w1 w2 w3 =
      (((r + 56#64) ↦₆₄ ra.toBitVec) ∗
        (((r + 48#64) ↦₆₄ keyOf t) ∗ ((r + 40#64) ↦₆₄ lxOff x (keyOf t)) ∗
          ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗
          ((r + 16#64) ↦₆₄ w2) ∗ ((r + 8#64) ↦₆₄ w1) ∗ (r ↦₆₄ w0)) ∗
        StackCells x.lo r ∗
        ((((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec ls.img.us) ∗ SRest t.regs.r14.toBitVec ls.img) ∗
          V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
          WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb ls.lxws) ∗ R)) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := fr_addr hr
  unfold Mem7 Pushed Frame7 LSCells
  rw [storeCells_eq, e1, e2, e3, e4, e5, e6, e7, e0]

omit [XHost] in
/-- **A level-list node's units in the image**: its header unit, its fields (`FieldsOK2`: the length as the 64-bit
value at unit `h+2`, the handles as units from `h+4`), inside the arena, the handle and the length below `2^32`. -/
theorem ls_words {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {hs : List Handle}
    (hv : st.viewLs? h = some hs) :
    (∃ res, HdrOK (hdrAt img.us h) (.ls hs) (st.hdrD h) res) ∧ FieldsOK2 img.us h (.ls hs) ∧
      h + 4 + hs.length ≤ img.us.length ∧ h < 2 ^ 32 ∧ hs.length < 2 ^ 32 := by
  have hn := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  obtain ⟨hhdr, hf⟩ := hok.arena.node h ent hent
  have hd : st.hdrD h = ent.hdr := by
    simp only [Store.hdrD, Store.hdr?, hent, Option.map_some, Option.getD_some]
  have hspan := hok.wf2.span h ent hent
  have h2 := hok.wf2.top_le
  have h3 := hok.wf2.cap_le
  have h4 := hok.arena.len
  have hfit := hok.wf2.fits h ent hent
  rw [hev] at hhdr hf hspan hfit
  have hu : (Node.ls hs).units = 2 * (2 + (hs.length + 1) / 2) := by
    simp [Node.units, Node.small, Node.words]
  rw [hu] at hspan
  obtain ⟨-, hs2⟩ := hspan
  have hlen : hs.length < 2 ^ 32 := by simpa [Node.fits] using hfit
  refine ⟨⟨st.resBit h, by rw [hd]; exact hhdr⟩, hf, ?_, ?_, hlen⟩ <;>
    (try simp only [ConLecheX86.Model.Handle] at hs2 h2 h3 h4 ⊢) <;> lia

omit [XHost] in
/-- `MemLoop` with the frame at `r` (= the entry's stack pointer `- 56`). -/
theorem memLoop_fr {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {n vs need : Nat} {w2 : BitVec 64} {cells : List (BitVec 32)} {r : BitVec 64}
    (hr : r = t.regs.rsp.toBitVec - BitVec.ofNat 64 56) :
    MemLoop x R ra t ls n vs w2 need cells =
      (((r + 56#64) ↦₆₄ ra.toBitVec) ∗
        (((r + 48#64) ↦₆₄ keyOf t) ∗ ((r + 40#64) ↦₆₄ lxOff x (keyOf t)) ∗
          ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ BitVec.ofNat 64 need) ∗
          ((r + 16#64) ↦₆₄ w2) ∗ ((r + 8#64) ↦₆₄ BitVec.ofNat 64 vs) ∗
          (r ↦₆₄ BitVec.ofNat 64 n)) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (r - BitVec.ofNat 64 need) cells) ∗
        StackCells x.lo (r - BitVec.ofNat 64 need) ∗
        ((((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec ls.img.us) ∗ SRest t.regs.r14.toBitVec ls.img) ∗
          V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb ls.lxws) ∗ R)) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := fr_addr hr
  unfold MemLoop Pushed Frame7 LSCells bufAt
  rw [storeCells_eq, limitCell_eq, e1, e2, e3, e4, e5, e6, e7, e0]

end ConLecheX86.Hand.Prove.F5c.ILPX.Lmiss

namespace ConLecheX86.Hand.Prove.F5c.ILPX

open ConLecheX86.Hand.Lx

open ConLecheX86.F2.Prove.F5c ILPX.Lmiss

variable [XHost]

set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
/-- **The region of `inst_lparams_gx__lmiss`**: from the cut `.lmiss n vs w2 w3` (the const arm's list `vs` past its
cutoff and not in LX, `rax = vs`, the frame's words 0 and 1 the name and the list), the buffer of
`need = 16 ⌈4 |hs| / 16⌉` bytes carved below the frame and the list loop's first round, or a give-up. -/
theorem r_lmiss {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (H : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n vs : Nat)
    (w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.lmiss n vs w2 w3) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt⟩, h13, hmiss⟩, hv, hlpv, hrax, hlx⟩ := hpre
  obtain ⟨hdft, ⟨⟨hpp, hpairs, hsh, htab, hlxb, hrbx, hrbp, hr12, hrdi, ⟨E, hdecE⟩, hlp, hfit⟩, hbnd⟩, hacc, hal⟩ := id hF
  obtain ⟨hok, hvok, hLok, hwl, hwb, hsl⟩ := id hpp
  obtain ⟨⟨hsa, hva, hla, hwa, harea⟩, hlxacc⟩ := id hacc
  have hcs : cStackSlack = 331776 := rfl
  have hfit1 := hfit.1
  have hB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.arena
  obtain ⟨hdn, hdls⟩ := const_kids hok.wf hv
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hdls
  obtain ⟨hs, hvl, -, -⟩ := ConLecheX86.Link.decodeLs_inv hL
  obtain ⟨-, ⟨hfl1, hfli⟩, hlw, hvs32, hlen32⟩ := ls_words hok hvl
  have haw : s.regs.rax.toBitVec.toNat < x.img.us.length := by rw [hrax]; lia
  have haw3 : s.regs.rax.toBitVec.toNat + 2 + 1 < x.img.us.length := by rw [hrax]; lia
  have hsp' : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hfr : StackAt 56 t.regs.rsp.toBitVec := harea.guard (by lia)
  have hfw : WrOK s.regs.rsp.toBitVec 64 := by rw [hsp]; exact hfr.2
  have hfr' : RdOK s.regs.rsp.toBitVec 64 := by rw [hsp]; exact hfr.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  obtain ⟨need, hneed⟩ : ∃ need, need = 16 * ((4 * hs.length + 15) / 16) := ⟨_, rfl⟩
  have eN : u64At x.img.us (s.regs.rax.toBitVec.toNat + 2) * 4#64 + 15#64 &&& 18446744073709551600#64 =
      BitVec.ofNat 64 need := by
    rw [hrax, hfl1]
    apply BitVec.eq_of_toNat_eq
    rw [LiftGo.and_m16_toNat]
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    lia
  have hOK0 : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hpp hsh htab hva
  rw [mem7_fr hsp, ← h15, ← h14, ofArgs_eq, limitCell_eq]
  xrunH hk
  ·
    xend
    exact go_exh GiveUp.exhausted h14 h15 hdf hkept (drop_of (by xent) hm)
  ·
    xend
    exact go_exh GiveUp.exhausted h14 h15 hdf hkept (drop_of (by xent) hm)
  ·
    have hu1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
    have hu2 : (s.regs.rsp.toBitVec - x.lim).ult (u64At x.img.us (s.regs.rax.toBitVec.toNat + 2) * 4#64 + 15#64 &&& 18446744073709551600#64) = false := by assumption
    rw [eN] at hu2
    have hu1' : ¬ s.regs.rsp.toBitVec.toNat < x.lim.toNat := by
      intro h; simp only [BitVec.ult, decide_eq_false_iff_not] at hu1; exact hu1 h
    have hneed64 : need < 2 ^ 64 := by lia
    have hu2' : need ≤ s.regs.rsp.toBitVec.toNat - x.lim.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hu2
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hu2
      lia
    have hroom : x.lo.toNat + need ≤ s.regs.rsp.toBitVec.toNat := by lia
    rw [stackCells_below hroom]
    refine exitS_carve (b := s.regs.rsp.toBitVec - BitVec.ofNat 64 need) (n := need) (k := need / 4)
      (by xent) (by lia) (by lia) (fun cells hcl => ?_)
    have hpos : 0 < hs.length := by
      cases hs with
      | nil =>
        exfalso
        obtain ⟨hs', hv', -, hl'⟩ := ConLecheX86.Link.decodeLs_inv hL
        rw [hvl] at hv'; cases hv'
        have h1 := ConLecheX86.Link.hasLP_specLs hok.wf hL
        cases hl'
        rw [hlpv] at h1; cases h1
      | cons a l => exact Nat.succ_pos _
    xcut (.el n vs hs need 0 cells (LS.ofArgs x) w2)
    · refine ⟨⟨?_, hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt, hmiss, hv, hlpv, hlx, hvl, hlen32, hneed,
        by lia, hpos, by lia, ?_, ?_, rfl⟩, ?_, ?_, hOK0⟩
      · rw [eN, hsp]; rfl
      · show u64At x.img.us (s.regs.rax.toBitVec.toNat + 2) = BitVec.ofNat 64 hs.length
        rw [hrax, hfl1]
      · show s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64 + 16#64 = t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * vs + 16)
        rw [h15, show s.regs.rax.toBitVec = BitVec.ofNat 64 vs by rw [← hrax]; simp]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        lia
      · simp only [List.take_zero, List.map_nil]; exact lvsX_nil _
      · intro r hr; simp at hr
    · rw [memLoop_fr hsp, ← h15, ← h14, ofArgs_eq]
      rw [eN] at hm
      xsep hm

end ConLecheX86.Hand.Prove.F5c.ILPX
