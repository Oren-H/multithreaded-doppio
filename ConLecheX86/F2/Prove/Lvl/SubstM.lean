import ConLecheX86.F2.Prove.Lvl.SubstMGo
import ConLecheX86.F2.Prove.Lvl.SubstWrap
import ConLecheX86.Prove.Env.InstallQuotLem
import ConLecheX86.F2.Store.GivenUnits
import ConLecheX86.Prove.F7.WcR4Aux

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.F2.Prove.F5c (SubstArgs lvlSubstC)
open ConLecheX86.F2.Prove.Lvl.Subst (kid_lt kidHdr lnode tag8 tagNe8 noLP_ne20 and512 lo_half0 rd32 eq32 any_of step_refl
  substLW_noLP substLW_param toNat_sub_lit u32Of_lt setW_ofNat split8)

namespace ConLecheX86.F2.Prove.Lvl.SubstM

/-! ## The frame -/

/-- The memo's words are its 2048 bytes. -/
theorem words_region {a : BitVec 64} {ws : List (BitVec 64)} (h : ws.length = 256) : (a ↦₆₄* ws) ⊢ memRegion a 2048 := by
  have e := ConLecheX86.Prove.Env.InstallQuot.words_region a ws (by rw [h]; decide)
  rwa [h] at e

/-- The frame of `lvl_subst_m` at the top of the stack area: three saved registers, the memo's 2048 bytes, the return cell
of the walk's call. -/
theorem splitM {lo r : BitVec 64} (h : lo.toNat + 2080 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗
      memRegion (r - 2072#64) 2048 ∗ memRegion (r - 2080#64) 8 ∗
        memRegion lo ((r - 2080#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e24 : (r - 24#64).toNat = r.toNat - 24 := toNat_sub_lit (n := 24) (by lia) (by decide)
  have e2072 : (r - 2072#64).toNat = r.toNat - 2072 := toNat_sub_lit (n := 2072) (by lia) (by decide)
  have e8 : (r - 8#64).toNat = r.toNat - 8 := toNat_sub_lit (n := 8) (by lia) (by decide)
  have e16 : (r - 16#64).toNat = r.toNat - 16 := toNat_sub_lit (n := 16) (by lia) (by decide)
  rw [split8 (by lia), split8 (r := r - 8#64) (by lia), split8 (r := r - 8#64 - 8#64) (by
      rw [show r - 8#64 - 8#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; lia)]
  rw [show r - 8#64 - 8#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 16#64 - 8#64 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have h1 := memRegion_split_below (lo := lo) (r := r - 24#64) (n := 2048) (by lia)
  rw [h1, show r - 24#64 - BitVec.ofNat 64 2048 = r - 2072#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (r - 24#64).toNat - 2048 - lo.toNat = (r - 2072#64).toNat - lo.toNat by lia,
    split8 (r := r - 2072#64) (by lia), show r - 2072#64 - 8#64 = r - 2080#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem fa24 (r : BitVec 64) : r - 2072#64 + 2048#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem fa16 (r : BitVec 64) : r - 2072#64 + 2056#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem fa8 (r : BitVec 64) : r - 2072#64 + 2064#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem fa0 (r : BitVec 64) : r - 2072#64 + 2072#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem far (r : BitVec 64) : r - 2072#64 + 2080#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem fab (r : BitVec 64) : r - 2072#64 - 8#64 = r - 2080#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem fb24 (r : BitVec 64) : (r - 24#64 - (r - 2080#64)).toNat + 8 ≤ 2080 + 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem fb16 (r : BitVec 64) : (r - 16#64 - (r - 2080#64)).toNat + 8 ≤ 2080 + 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem fb8 (r : BitVec 64) : (r - 8#64 - (r - 2080#64)).toNat + 8 ≤ 2080 + 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem fb0 (r : BitVec 64) : (r - (r - 2080#64)).toNat + 8 ≤ 2080 + 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- One word more is 0. -/
theorem zero_step {ws : List (BitVec 64)} {i : Nat} {v : BitVec 64} (hl : ws.length = 256) (hv : v = 0#64)
    (hz : ∀ j, j < i → ws.getD j 0#64 = 0#64) (hi : i < 256) {j : Nat} (hj : j < i + 1) :
    (ws.set i v).getD j 0#64 = 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hij : i = j
  · subst hij
    simp only [if_true, if_pos (show i < ws.length by lia), Option.getD_some]
    exact hv
  · rw [if_neg hij, ← List.getD_eq_getElem?_getD]
    exact hz j (by lia)

/-! ## The cuts -/

/-- The entry; the head of the loop that sets the memo's words to 0. -/
inductive ECut | entry | zero

variable [XHost]

/-- What the entry knows, at the caller's state `t`. -/
structure EPre (V : Tables2) (y : SubstArgs V) (t : MachineData) : Prop where
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  df : t.df = false
  args : (lvlSubstMC V).args y t.noMem
  acc : (lvlSubstMC V).acc y t.noMem
  stk : StackAt 0 t.regs.rsp.toBitVec

/-- At the loop head: the frame is made, `rbx`, `rbp`, `r12` hold the name, the level and the memo's address, the words
below `r8` are 0. -/
structure ZPre (V : Tables2) (y : SubstArgs V) (t s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 2072#64
  r12 : s.regs.r12.toBitVec = t.regs.rsp.toBitVec - 2072#64
  rbx : s.regs.rbx.toBitVec.toNat = y.L.ksL.getD 0 0
  rbp : s.regs.rbp.toBitVec.toNat = y.L.vsL.getD 0 0
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  rcx : s.regs.rcx = t.regs.rcx
  rdx : s.regs.rdx.toBitVec = 0#64
  df : s.df = false
  kept : Kept t s
  room : y.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat
  lt : s.regs.r8.toBitVec.toNat < 256

/-- The memory at the loop head. -/
def ZMem (V : Tables2) (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ws : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 2072#64) ↦₆₄* ws) ∗ memRegion (t.regs.rsp.toBitVec - 2080#64) 8 ∗
    memRegion y.lo ((t.regs.rsp.toBitVec - 2080#64).toNat - y.lo.toNat) ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.img ∗ V.cells t.regs.r14.toBitVec y.vi ∗ y.L.cells ∗
      LimitCell t.regs.r14.toBitVec y.lim) ∗ R

/-- The memory at the loop head with `i` words done. -/
def ZMemP (V : Tables2) (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (m : DataMem) : Prop :=
  ∃ ws : List (BitVec 64), ws.length = 256 ∧ (∀ j, j < i → ws.getD j 0#64 = 0#64) ∧ m ⊨ ZMem V y R ra t ws

def ecuts (V : Tables2) (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ECut where
  lab | .entry => "lvl_subst_m" | .zero => "lvl_subst_m__zero"
  pre
    | .entry => fun s => s = t
    | .zero => fun s => ZPre V y t s
  mem
    | .entry => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((lvlSubstMC V).pre y t.noMem ∗ R))
    | .zero => fun s => ZMemP V y R ra t s.regs.r8.toBitVec.toNat
  meas
    | .entry => fun _ => 257
    | .zero => fun s => 256 - s.regs.r8.toBitVec.toNat

set_option maxHeartbeats 8000000 in
/-- The entry: a parameter, a level without a parameter, or the frame and the loop. -/
theorem r_entryE {k : Nat} (hk : XInfixAt codeW k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (hp : EPre V y t) :
    (ecuts V y R ra t).Region ((lvlSubstMC V).Outcome 0 y R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨hal, hdf, hargs, hacc, hstk⟩ := hp
  obtain ⟨st, img, vi, ⟨xb, xws, ks, vs, ksL, vsL⟩, lim, lo⟩ := y
  obtain ⟨⟨hok, hV, hL, ⟨hks, hvs, hdxn⟩, hdc, hfit⟩, w, p, z, hxw, hk0, hv1, hksL, hvsL⟩ := hargs
  dsimp only at hxw hk0 hv1 hksL hvsL
  subst hk0 hv1 hksL hvsL
  have hl1 : xws.length = 1 := by rw [hxw]; rfl
  obtain ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, ⟨hrx, -, -⟩, hsa⟩ := hacc
  obtain ⟨hn1, ⟨-, hkv⟩, ⟨-, hvv⟩, hdec, hxb⟩ := hL
  replace hok : StoreImgOK2 st img := hok
  replace hV : V.ok st img vi := hV
  replace hVA : V.acc s.regs.r14.toBitVec vi := hVA
  replace hdc : (st.decodeL s.regs.rcx.toBitVec.toNat).isSome = true := hdc
  replace hfit : lo.toNat + cStackSlack ≤ lim.toNat ∧ lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := hfit
  replace hsa : StackArea lo s.regs.rsp.toBitVec := hsa
  replace hBw : RdOK s.regs.r15.toBitVec (4 * img.us.length) := hBw
  replace hS4 : WrOK s.regs.r14.toBitVec 4096 := hS4
  replace hrx : RdOK xb (8 * xws.length) := hrx
  have hn1' : s.regs.rdx.toBitVec.toNat = 1 := hn1
  have hp0 : u32Of xws 0 = p := hkv 0 (by show 0 < s.regs.rdx.toBitVec.toNat; lia)
  have hz1 : u32Of xws 1 = z := hvv 0 (by show 0 < s.regs.rdx.toBitVec.toNat; lia)
  have hp32 : p < 2 ^ 32 := by rw [← hp0]; exact u32Of_lt _ _
  have hz32 : z < 2 ^ 32 := by rw [← hz1]; exact u32Of_lt _ _
  have hdi : s.regs.rdi.toBitVec = xb := by simpa [ULoc.addr] using hks
  have hsi : s.regs.rsi.toBitVec = xb + 4#64 := by simpa [ULoc.addr] using hvs
  have hxbl := xb.isLt
  have hok0 : (s.regs.rdi.toBitVec - xb).toNat = 4 * 0 := by rw [hdi]; simp
  have hok1 : (s.regs.rsi.toBitVec - xb).toNat = 4 * 1 := by rw [hsi]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr0 : RdOK s.regs.rdi.toBitVec 4 := by rw [hdi]; simpa using hrx.sub 0 4 (by lia)
  have hr1 : RdOK s.regs.rsi.toBitVec 4 := by rw [hsi]; exact hrx.sub 4 4 (by lia)
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1; rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hn := ConLecheX86.Link.isSome_nodes_of_decodeL hdc
  obtain ⟨hhl, hh32⟩ := kid_lt hok hn
  have hax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = s.regs.rcx.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  have hail : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat < img.us.length := by lia
  have hbit : (img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat 0#32).toNat.testBit 9 =
      st.hasLP s.regs.rcx.toBitVec.toNat := by
    rw [hax]
    have e := kidHdr hok hn
    simp only [hdrAt, BitVec.toNat_setWidth] at e
    rw [Nat.mod_eq_of_lt (by have := (img.us.getD s.regs.rcx.toBitVec.toNat 0).isLt; lia)] at e
    exact e
  simp only [lvlSubstMC, ConLecheX86.F2.Prove.F5c.lvlSubstC, StoreCells2, HotCells, LPLists.cells, ULoc.cells, LimitCell,
    StackCells, MachineData.noMem, emp_sepConj, sepConj_emp]
  xnormt
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hBw (fun hUn => ?_)
  obtain ⟨rh0, ah0⟩ := hUn.tag (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)) hail
  obtain ⟨rh4, ah4⟩ := hUn.unit0 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)) hail
  refine ConLecheX86.F2.Store.Given.wpS_rd (ea := s.regs.rdi.toBitVec) (w := .W32) (X86WP.Heap.MemRd.of_words64RO_in_at (w := .W32) (a := xb) (ws := xws)
    (by xent) rfl (by rw [hok0]; decide) (by rw [hok0, hl1]; decide)) (fun rnm => ?_)
  refine ConLecheX86.F2.Store.Given.wpS_rd (ea := s.regs.rsi.toBitVec) (w := .W32) (X86WP.Heap.MemRd.of_words64RO_in_at (w := .W32) (a := xb) (ws := xws)
    (by xent) rfl (by rw [hok1]; decide) (by rw [hok1, hl1]; decide)) (fun rvl => ?_)
  cases hlp : st.hasLP s.regs.rcx.toBitVec.toNat
  ·
    have hz : img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat 0#32 &&& 512#32 = 0#32 := by
      rw [and512, hbit, hlp]; rfl
    have m20 := noLP_ne20 hok hax hdc hlp
    xstep 4
    rotate_left
    · exact absurd (by assumption) m20
    intro m0 hm0
    xgoto hk hm0
    xstep 3
    rotate_left
    · rename_i h; rw [hz] at h; exact absurd h (by decide)
    xrun hk
    xend
    refine Subst.ret_wrap (V := V) rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ?_ hok hV hVA ?_
    · try dsimp only
      rw [hax]; exact substLW_noLP hlp
    · simp only [StoreCells2, HotCells, LPLists.cells, ULoc.cells, LimitCell, StackCells, emp_sepConj, sepConj_emp]
      xsep hm
  · have hz : img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat 0#32 &&& 512#32 = 512#32 := by
      rw [and512, hbit, hlp]; rfl
    have hz' : img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat 0#32 &&& 512#32 ≠ 0#32 := by
      rw [hz]; decide
    have har := hok.arena
    obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hdc
    by_cases hpar : ∃ nh, st.viewL? s.regs.rcx.toBitVec.toNat = some (.param nh)
    ·
      obtain ⟨nh, hv⟩ := hpar
      obtain ⟨hlen, htag, hfo⟩ := lnode hok.wf2 har hv
      simp only [tagOf] at htag
      simp only [FieldsOK2] at hfo
      have hX8 := tag8 (us := img.us) hax htag
      have hail3 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat + 3 < img.us.length := by lia
      have hnm : nh < 2 ^ 32 := by
        rcases U with _ | u1 | ⟨u1, u2⟩ | ⟨u1, u2⟩ | p1
        · have h := decodeL_inv hU; rw [hv] at h; cases h
        · obtain ⟨a, h, -⟩ := decodeL_inv hU; rw [hv] at h; cases h
        · obtain ⟨a, b, h, -⟩ := decodeL_inv hU; rw [hv] at h; cases h
        · obtain ⟨a, b, h, -⟩ := decodeL_inv hU; rw [hv] at h; cases h
        · obtain ⟨nh', h, hlt, -⟩ := decodeL_inv hU
          rw [hv] at h; cases h; exact Nat.lt_trans hlt hh32
      have hr9 := lo_half0 hax hfo hnm (by decide)
      have hX : (img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat + 2) 0#32).toNat = nh := by
        have h := hr9
        rwa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))] at h
      obtain ⟨rh2, ah2⟩ := hUn.unit (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)) 8 2 rfl (by lia)
      xrun hk
      ·
        rename_i hb
        rw [rd32 hok0, hp0] at hb
        have hne : nh ≠ p := by
          intro he
          apply beq_eq_false_iff_ne.mp hb
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32, ← he]; exact hX
        xend
        refine Subst.ret_wrap (V := V) rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ?_ hok hV hVA ?_
        · try dsimp only
          rw [hax, substLW_param hlp hv, one_pair p z nh, if_neg hne]; rfl
        · simp only [StoreCells2, HotCells, LPLists.cells, ULoc.cells, LimitCell, StackCells, emp_sepConj, sepConj_emp]
          xsep hm
      ·
        rename_i hb
        rw [rd32 hok0, hp0] at hb
        have he : nh = p := by
          have := congrArg BitVec.toNat hb
          rw [hX, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32] at this; exact this
        xend
        refine Subst.ret_wrap (V := V) rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ?_ hok hV hVA ?_
        · try dsimp only
          rw [rd32 hok1, hz1, setW_ofNat hz32, substLW_param hlp hv, one_pair p z nh, if_pos he]; rfl
        · simp only [StoreCells2, HotCells, LPLists.cells, ULoc.cells, LimitCell, StackCells, emp_sepConj, sepConj_emp]
          xsep hm
    ·
      have m20 : BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat 0#32) ≠
          20#8 := by
        rcases U with _ | u1 | ⟨u1, u2⟩ | ⟨u1, u2⟩ | p1
        · obtain ⟨-, htag, -⟩ := lnode hok.wf2 har (decodeL_inv hU)
          simp only [tagOf] at htag
          exact tagNe8 (tag8 (us := img.us) hax htag) 20
        · obtain ⟨a, hv, -, -⟩ := decodeL_inv hU
          obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
          simp only [tagOf] at htag
          exact tagNe8 (tag8 (us := img.us) hax htag) 20
        · obtain ⟨a, b, hv, -, -, -, -⟩ := decodeL_inv hU
          obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
          simp only [tagOf] at htag
          exact tagNe8 (tag8 (us := img.us) hax htag) 20
        · obtain ⟨a, b, hv, -, -, -, -⟩ := decodeL_inv hU
          obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
          simp only [tagOf] at htag
          exact tagNe8 (tag8 (us := img.us) hax htag) 20
        · obtain ⟨nh, hv, hlt, -⟩ := decodeL_inv hU
          exact absurd ⟨nh, hv⟩ hpar
      cases hcmp : s.regs.rsp.toBitVec.ult lim
      · have hg : lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hcmp
          exact hcmp
        have hroom : lo.toNat + 331776 ≤ s.regs.rsp.toBitVec.toNat := by
          have := hfit.1; unfold cStackSlack at this; lia
        obtain ⟨hrdF, hwrF⟩ := StackArea.guard (slack := 2080) hsa (by lia)
        have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
          have := hwrF.sub 2072 8 (by lia)
          rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 2080 + BitVec.ofNat 64 2072 = s.regs.rsp.toBitVec - 8#64 by
            ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
        have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := by
          have := hwrF.sub 2064 8 (by lia)
          rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 2080 + BitVec.ofNat 64 2064 = s.regs.rsp.toBitVec - 16#64 by
            ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
        have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := by
          have := hwrF.sub 2056 8 (by lia)
          rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 2080 + BitVec.ofNat 64 2056 = s.regs.rsp.toBitVec - 24#64 by
            ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
        rw [splitM (lo := lo) (r := s.regs.rsp.toBitVec) (by lia)]
        refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hBw (fun hUm => ?_)
        obtain ⟨rg0, ag0⟩ := hUm.tag (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)) hail
        obtain ⟨rg4, ag4⟩ := hUm.unit0 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)) hail
        xstep 4
        rotate_left
        · exact absurd (by assumption) m20
        intro m0 hm0
        xgoto hk hm0
        xstep 3
        · exact absurd (by assumption) hz'
        xrun hk
        all_goals (try exact absurd (hcmp.symm.trans ‹s.regs.rsp.toBitVec.ult lim = true›) Bool.false_ne_true)
        xcut .zero
        · refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hroom, by show (0 : Nat) < 256; decide⟩
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 _)).toNat = p
            rw [rd32 hok0, hp0]; exact setW_ofNat hp32
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 _)).toNat = z
            rw [rd32 hok1, hz1]; exact setW_ofNat hz32
        · have hm2 : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 2072#64) (8 * 256) ∗
              (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
                ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 2080#64) 8 ∗
                memRegion lo ((s.regs.rsp.toBitVec - 2080#64).toNat - lo.toNat) ∗
                (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img ∗ V.cells s.regs.r14.toBitVec vi ∗
                  (xb ↦₆₄ᵣ* xws) ∗ LimitCell s.regs.r14.toBitVec lim) ∗ R) := by
            simp only [StoreCells2, HotCells, LimitCell]
            show m ⊨ _ ∗ memRegion _ 2048 ∗ _
            xsep hm
          obtain ⟨ws, hl, hm3⟩ := ConLecheX86.Prove.Env.InstallQuot.sat_region_words (k := 256) (by decide) hm2
          refine ⟨ws, hl, fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
          simp only [ZMem, LPLists.cells, ULoc.cells, emp_sepConj, sepConj_emp]
          xsep hm3
      · xstep 4
        rotate_left
        · exact absurd (by assumption) m20
        intro m0 hm0
        xgoto hk hm0
        xstep 3
        · exact absurd (by assumption) hz'
        xrun hk
        all_goals (try exact absurd (hcmp.symm.trans ‹s.regs.rsp.toBitVec.ult lim = false›) (by decide))
        xend
        exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, any_of (by xent) hm⟩

set_option maxHeartbeats 8000000 in
/-- The loop that empties the memo, then the walk. -/
theorem r_zero {k : Nat} (hk : XInfixAt codeW k) (V : Tables2)
    (hgo : (goMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m_go"))
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (hp : EPre V y t) :
    (ecuts V y R ra t).Region ((lvlSubstMC V).Outcome 0 y R ra t) .zero := by
  xenter hk
  obtain ⟨hsp, h12, hbx, hbp, h13, h14, h15, hcx, hdx, hdf, hkept, hroom, hlt⟩ := hpre
  obtain ⟨hal, hdf0, hargs, hacc, hstk⟩ := hp
  obtain ⟨st, img, vi, ⟨xb, xws, ks, vs, ksL, vsL⟩, lim, lo⟩ := y
  obtain ⟨⟨hok, hV, hL, ⟨hks, hvs, hdxn⟩, hdc, hfit⟩, w, p, z, hxw, hk0, hv1, hksL, hvsL⟩ := hargs
  dsimp only at hxw hk0 hv1 hksL hvsL hbx hbp hroom
  subst hxw hk0 hv1 hksL hvsL
  obtain ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, ⟨hrx, -, -⟩, hsa⟩ := hacc
  obtain ⟨hn1, ⟨-, hkv⟩, ⟨-, hvv⟩, hdec, hxb⟩ := hL
  simp only [MachineData.noMem] at hdxn hdc hfit hVA hsa hBw hS4
  have hbx' : s.regs.rbx.toBitVec.toNat = p := by simpa using hbx
  have hbp' : s.regs.rbp.toBitVec.toNat = z := by simpa using hbp
  have hp32 : p < 2 ^ 32 := by
    have h1 := hkv 0 (by rw [hn1]; exact Nat.zero_lt_one)
    have h2 : u32Of [w] 0 = p := by simpa using h1
    rw [← h2]; exact u32Of_lt _ _
  have hz32 : z < 2 ^ 32 := by
    have h1 := hvv 0 (by rw [hn1]; exact Nat.zero_lt_one)
    have h2 : u32Of [w] 1 = z := by simpa using h1
    rw [← h2]; exact u32Of_lt _ _
  have hzd : (st.decodeL z).isSome = true := hdec z (by rw [hn1]; simp)
  have hr := t.regs.rsp.toBitVec.isLt
  have e2072 : (t.regs.rsp.toBitVec - 2072#64).toNat = t.regs.rsp.toBitVec.toNat - 2072 :=
    toNat_sub_lit (n := 2072) (by lia) (by decide)
  have e2080 : (t.regs.rsp.toBitVec - 2080#64).toNat = t.regs.rsp.toBitVec.toNat - 2080 :=
    toNat_sub_lit (n := 2080) (by lia) (by decide)
  obtain ⟨hrdF, hwrF⟩ := StackArea.guard (slack := 2080) hsa (by lia)
  have hwM : WrOK s.regs.r12.toBitVec 2048 := by
    rw [h12]
    have := hwrF.sub 8 2048 (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 2080 + BitVec.ofNat 64 8 = t.regs.rsp.toBitVec - 2072#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  clear hmem
  intro mm hmm
  obtain ⟨ws, hlen, hz, hmm⟩ := hmm
  revert mm
  show wpS _ _ _ _ (SepProp.Satisfies _)
  have hoff : (s.regs.r12.toBitVec + s.regs.r8.toBitVec * 8#64 - s.regs.r12.toBitVec).toNat = 8 * s.regs.r8.toBitVec.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have := s.regs.r12.toBitVec.isLt; lia
  simp only [ZMem, StoreCells2, HotCells, LPLists.cells, ULoc.cells, LimitCell, emp_sepConj, sepConj_emp]
  rw [← h12, ← h14, ← h15]
  xrun hk
  ·
    have hne : s.regs.r8.toBitVec.toNat + 1 ≠ 256 := by
      intro e
      have h1 : (s.regs.r8.toBitVec + 1#64 == 256#64) = false := by assumption
      have h2 : s.regs.r8.toBitVec + 1#64 = 256#64 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia
      rw [h2] at h1; simp at h1
    have h8 : (s.regs.r8.toBitVec + 1#64).toNat = s.regs.r8.toBitVec.toNat + 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia
    xcut .zero
    · exact ⟨hsp, h12, hbx, hbp, h13, h14, h15, hcx, hdx, hdf, hkept, hroom, by show (_ + _ : BitVec 64).toNat < 256; rw [h8]; lia⟩
    · refine ⟨ws.set s.regs.r8.toBitVec.toNat s.regs.rdx.toBitVec, by rw [List.length_set]; exact hlen, ?_, ?_⟩
      · intro j hj
        replace hj : j < s.regs.r8.toBitVec.toNat + 1 := by rw [← h8]; exact hj
        exact zero_step hlen hdx hz hlt hj
      · simp only [ZMem, StoreCells2, HotCells, LPLists.cells, ULoc.cells, LimitCell, emp_sepConj, sepConj_emp]
        rw [← h12, ← h14, ← h15]
        xsep hm
    · show 256 - (s.regs.r8.toBitVec + 1#64).toNat < 256 - s.regs.r8.toBitVec.toNat
      rw [h8]; lia
  ·
    have h255 : s.regs.r8.toBitVec.toNat + 1 = 256 := by
      have h1 : s.regs.r8.toBitVec + 1#64 = 256#64 := by assumption
      have := congrArg BitVec.toNat h1
      rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; lia
    have hme : MemoM [p] [z] st (ws.set s.regs.r8.toBitVec.toNat s.regs.rdx.toBitVec) :=
      memoM_zero (by rw [List.length_set]; exact hlen)
        (fun j hj => zero_step hlen hdx hz hlt (by lia))
    have hfit1 : lo.toNat + cStackSlack ≤ lim.toNat := hfit.1
    have hslack : lo.toNat + 32 ≤ lim.toNat := by unfold cStackSlack at hfit1; lia
    have hcxN : s.regs.rcx.toBitVec.toNat = t.regs.rcx.toBitVec.toNat := by rw [hcx]
    have hdc' : (st.decodeL t.regs.rcx.toBitVec.toNat).isSome = true := hdc
    have hh32 := (kid_lt hok (ConLecheX86.Link.isSome_nodes_of_decodeL hdc')).2
    have hst0 : MStat V ⟨st, img, vi, [p], [z], p, z, s.regs.r12.toBitVec,
        ws.set s.regs.r8.toBitVec.toNat s.regs.rdx.toBitVec, lim, lo, t.regs.rcx.toBitVec.toNat⟩ :=
      ⟨hok, hV, by simp [LvOK, hzd], one_pair p z, hp32, hz32, hzd, hme, hdc', hslack⟩
    have hsa80 : StackArea lo (t.regs.rsp.toBitVec - 2080#64) :=
      Subst.stackArea_below (n := 2080) hsa (by lia) rfl
    have e80 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 2080#64 := by rw [hsp]; exact fab _
    have hsts : StackAt 0 (t.regs.rsp.toBitVec - 2080#64) := Subst.stackAt0 (n := 2080) hsa (by lia) rfl
    rw [← e80] at hsa80 hsts
    rw [← e80]
    xcallHe hgo with (⟨st, img, vi, [p], [z], p, z, s.regs.r12.toBitVec,
        ws.set s.regs.r8.toBitVec.toNat s.regs.rdx.toBitVec, lim, lo, t.regs.rcx.toBitVec.toNat⟩ : MArgs V) (frame := F1)
    case hd => decide
    case hmem =>
      simp only [goMC, MCells, StoreCells2, HotCells, LimitCell, StackCells, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [memRegion_zero]
      first | xent | xentU
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; lia
    case hdf => exact hdf
    case hargs =>
      simp only [goMC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hst0, hbx', hbp', trivial, by simp only [BitVec.toNat_setWidth]; lia⟩
    case hacc =>
      simp only [goMC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14, h15]
      exact ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hwM, hsa80⟩
    case hstk => exact hsts
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s1 hres1
      simp only [goMC]
      refine wpS_open4 (fun st1 img1 vi1 ws1 hφ => ?_)
      obtain ⟨hmo, hok1, hV1, hVA1, hstep1, hext1, hdec1, hme1⟩ := hφ
      have hl1 := hme1.1
      simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmo hVA1
      simp only [MCells, StoreCells2, HotCells, LimitCell, StackCells]
      have b24 : s.regs.rsp.toBitVec + 2048#64 = t.regs.rsp.toBitVec - 24#64 := by rw [hsp]; exact fa24 _
      have b16 : s.regs.rsp.toBitVec + 2056#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp]; exact fa16 _
      have b8 : s.regs.rsp.toBitVec + 2064#64 = t.regs.rsp.toBitVec - 8#64 := by rw [hsp]; exact fa8 _
      have b0 : s.regs.rsp.toBitVec + 2072#64 = t.regs.rsp.toBitVec := by rw [hsp]; exact fa0 _
      have bb : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 2080#64 := by rw [hsp]; exact fab _
      have r24 : RdOK (s.regs.rsp.toBitVec + 2048#64) 8 := by
        rw [b24]; exact RdOK.within hrdF (fb24 _)
      have r16 : RdOK (s.regs.rsp.toBitVec + 2056#64) 8 := by
        rw [b16]; exact RdOK.within hrdF (fb16 _)
      have r8 : RdOK (s.regs.rsp.toBitVec + 2064#64) 8 := by
        rw [b8]; exact RdOK.within hrdF (fb8 _)
      have r0 : RdOK (s.regs.rsp.toBitVec + 2072#64) 8 := by
        rw [b0]; exact RdOK.within hrdF (fb0 _)
      rw [← b24, ← b16, ← b8, ← b0]
      xrun hk
      xend
      refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨rfl, rfl, rfl, h13, h14, h15⟩, sysv_ret_mem (by decide) ?_⟩, hkept, trivial⟩
      · show s.regs.rsp.toBitVec + 2080#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp]; exact far _
      · rw [memRegion_zero, emp_sepConj]
        refine SepProp.Satisfies.mono (SepProp.sepConj_mono
          (pointsTo64_memRegion t.regs.rsp.toBitVec ra.toBitVec)
          (SepProp.sepConj_mono_left (show (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img1 ∗
            V.cells t.regs.r14.toBitVec vi1 ∗ (xb ↦₆₄ᵣ* [w]) ∗ LimitCell t.regs.r14.toBitVec lim ∗
            StackCells lo t.regs.rsp.toBitVec) ⊢ _ from ?post))) ?sat
        case post =>
          simp only [lvlSubstMC, ConLecheX86.F2.Prove.F5c.lvlSubstC, MachineData.noMem, LPLists.cells, ULoc.cells,
            emp_sepConj, sepConj_emp]
          refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st1)
          refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img1)
          refine SepProp.entails_trans ?_ (SepProp.sepExists_intro vi1)
          exact SepProp.pure_intro ⟨hmo, hok1, hV1, by rw [← h14]; exact hVA1, hstep1⟩
        case sat =>
          simp only [StoreCells2, HotCells, LimitCell, StackCells]
          rw [splitM (lo := lo) (r := t.regs.rsp.toBitVec) (by lia)]
          rw [b24, b16, b8, b0, bb, h12, h14, h15] at hm
          refine SepProp.Satisfies.mono (entails_trans
            (?hzin : _ ⊢ ((t.regs.rsp.toBitVec - 2072#64) ↦₆₄* ws1) ∗ ?Fzz)
            (entails_trans (sepConj_mono_left (words_region hl1)) ?hzout)) hm
          case hzin => first | xent | xentU
          case hzout => xent

/-- **`lvl_subst_m` meets its contract**, given the walk's. -/
theorem lvl_subst_m_meets_code {k : Nat} (hk : XInfixAt codeW k) (V : Tables2)
    (hgo : (goMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m_go")) :
    (lvlSubstMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  have hp : EPre V y t := ⟨hal, hdf, hargs, hacc, hstk⟩
  exact (ecuts V y R ra t).runs_label (fun i => match i with
    | .entry => r_entryE hk V y R ra t hp
    | .zero => r_zero hk V hgo y R ra t hp) .entry rfl rfl hmem

end ConLecheX86.F2.Prove.Lvl.SubstM
