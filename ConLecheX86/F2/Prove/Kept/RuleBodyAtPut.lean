import ConLecheX86.F2.Prove.Kept.RuleBodyAtBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc FuelCell CRecAt CRecOK ListAt u32At RuleAt KindAt)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC FindArgs)
open ConLecheX86.Prove.F5c (StackCells StackFit WalkCells)

namespace ConLecheX86.F2.Prove.Kept.RBA.Proof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.RBA

open ConLecheX86.Prove.Kept (DImg DOK DCells ruleRead ruleHash keyW RArgs ruleGetC)
open ConLecheX86.F2.Prove.Kept (PArgs rulePutC)
open ConLecheX86.F2.Prove.Kept.RBA.Facts
open_if_ns ConLecheX86.F2.Prove.Kept.RBA

variable [XHost]

theorem ilp_pre (V : Tables2) (x : ConLecheX86.F2.Prove.F5c.LPArgs V) (t : MachineData) :
    (ConLecheX86.F2.Prove.F5c.ilpC V).pre x t = ConLecheX86.F2.Prove.F5c.LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec
      t.regs.rsp.toBitVec x.img x.vi x.gen x.ws := rfl

theorem lpMem_eq {V : Tables2} (x : ConLecheX86.F2.Prove.F5c.LPArgs V) (B S r : BitVec 64) (img : StoreImg2)
    (vi : V.Img) (g : BitVec 32) (ws : List (BitVec 64)) :
    ConLecheX86.F2.Prove.F5c.LPMem x B S r img vi g ws = (StoreCells2 B S img ∗ V.cells S vi ∗ x.L.cells ∗
      LimitCell S x.lim ∗ WalkCells S g x.wbase ws ∗ StackCells x.lo r) := rfl

def ilpOwn {V : Tables2} (x : ConLecheX86.F2.Prove.F5c.LPArgs V) (_ : MachineData) : SepProp :=
  (x.L.xb ↦₆₄* x.L.xws) ∗ (x.L.ks.own ∗ x.L.vs.own)

/-- What the call gets of it: the same cells, read-only (`LPLists.cells`). -/
def ilpLent {V : Tables2} (x : ConLecheX86.F2.Prove.F5c.LPArgs V) (_ : MachineData) : SepProp :=
  x.L.cells

/-- The rest of `ilpC`'s pre. -/
def ilpQ {V : Tables2} (x : ConLecheX86.F2.Prove.F5c.LPArgs V) (t : MachineData) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗
    StackCells x.lo t.regs.rsp.toBitVec

/-- What the caller keeps of `ilpC`'s post: all of it but the lent words. -/
def ilpQ' {V : Tables2} (x : ConLecheX86.F2.Prove.F5c.LPArgs V) (t s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64),
    ⌜instLPWTF2 memoAlways x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec gen' x.wbase ws' ∗
      StackCells x.lo t.regs.rsp.toBitVec)

omit [XHost] in
theorem store_noRO' (B S : BitVec 64) (img : StoreImg2) : SepProp.NoRO (StoreCells2 B S img) := by
  have hw : ∀ (a : BitVec 64) (vs : List (BitVec 32)), SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
    intro a vs
    induction vs generalizing a with
    | nil => exact SepProp.NoRO.emp
    | cons v vs ih => exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)
  have hr : ∀ (a : BitVec 64) (vs : List (BitVec 32)), SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
    intro a vs
    induction vs generalizing a with
    | nil => exact SepProp.NoRO.emp
    | cons v vs ih => exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)
  unfold StoreCells2 HotCellsLam2 HotCellsPi2 HotCellsApp2
  repeat' with_reducible apply SepProp.NoRO.sepConj
  all_goals first | with_reducible exact SepProp.NoRO.pointsTo64 _ _ | with_reducible exact SepProp.NoRO.pointsTo32 _ _ | with_reducible exact hr _ _ | with_reducible exact hw _ _

omit [XHost] in
theorem ilp_rest_noRO {V : Tables2} (B S lo r wb : BitVec 64) (img : StoreImg2) (vi : V.Img) (lim : BitVec 64)
    (g : BitVec 32) (ws : List (BitVec 64)) :
    SepProp.NoRO (StoreCells2 B S img ∗ V.cells S vi ∗ LimitCell S lim ∗ WalkCells S g wb ws ∗ StackCells lo r) :=
  (store_noRO' _ _ _).sepConj ((V.noro _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    (((SepProp.NoRO.pointsTo32 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
      (SepProp.NoRO.pointsToWords64 _ _))).sepConj (SepProp.NoRO.memRegion _ _))))

theorem ilp_hpre (V : Tables2) (x : ConLecheX86.F2.Prove.F5c.LPArgs V) (t : MachineData) :
    ilpLent x t ∗ ilpQ x t ⊢ (ConLecheX86.F2.Prove.F5c.ilpC V).pre x t := by
  rw [ilp_pre, lpMem_eq]
  unfold ilpLent ilpQ
  rw [sepConj_left_comm x.L.cells, sepConj_left_comm x.L.cells]
  exact entails_refl _

theorem ilp_hpost (V : Tables2) (x : ConLecheX86.F2.Prove.F5c.LPArgs V) (t s : MachineData) :
    (ConLecheX86.F2.Prove.F5c.ilpC V).post x t s ⊢ ilpQ' x t s ∗ anyHeap := by
  simp only [ConLecheX86.F2.Prove.F5c.ilpC, ilpQ']
  refine Lend.post_sepExists fun st' => Lend.post_sepExists fun img' => Lend.post_sepExists fun vi' =>
    Lend.post_sepExists fun gen' => Lend.post_sepExists fun ws' => ?_
  refine pure_elim (fun hφ => ?_)
  rw [lpMem_eq, sepConj_left_comm (V.cells _ _) x.L.cells,
    sepConj_left_comm (StoreCells2 _ _ _) x.L.cells, sepConj_comm x.L.cells]
  exact sepConj_mono (pure_intro hφ) (entails_anyHeap _)

theorem ilp_hnoro (V : Tables2) (x : ConLecheX86.F2.Prove.F5c.LPArgs V) (t s : MachineData) :
    SepProp.NoRO (ilpQ' x t s) :=
  SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
    SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (ilp_rest_noRO _ _ _ _ _ _ _ _ _ _)

theorem ilp_lend {V : Tables2} (h : (ConLecheX86.F2.Prove.F5c.ilpC V).Meets 0 (Kraken.Labels.label! "inst_lparams")) :
    (X86WP.Heap.lendC (ConLecheX86.F2.Prove.F5c.ilpC V) ilpOwn ilpQ ilpQ').Meets 0
      (Kraken.Labels.label! "inst_lparams") :=
  X86WP.Heap.meets_lend h ilpOwn ilpLent ilpQ ilpQ' (fun x _ => ConLecheX86.Prove.F5c.LPLend.lends_lists x.L) (ilp_hpre V)
    (ilp_hpost V) (ilp_hnoro V)

/-- The first `∃` of a lent call's post, with the owned words beside it. -/
theorem wpS_lend_open {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A O F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ (P a ∗ (O ∗ F))))) :
    wpS p Q E s (Satisfies (A ∗ ((O ∗ (∃∗ a, P a)) ∗ F))) := by
  rw [sepConj_comm O, sepConj_assoc]
  exact ConLecheX86.Prove.F5c.ILPTop.wpS_open1 h

theorem put_pre (x : PArgs) (t : MachineData) :
    rulePutC.pre x t = (DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab ∗
      X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.au ∗ ConLecheX86.F2.Prove.Kept.XwCells t.regs.r14.toBitVec x.xw) :=
  rfl

theorem put_post (x : PArgs) (t s : MachineData) :
    rulePutC.post x t s = (DCells t.regs.r14.toBitVec 904#64 608#64 616#64 (ConLecheX86.F2.Prove.Kept.ruleNew x) ∗
      X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.au ∗ ConLecheX86.F2.Prove.Kept.XwCells t.regs.r14.toBitVec (ConLecheX86.F2.Prove.Kept.wordsNew x)) := rfl

def lpA {V : Tables2} (x : RbaArgs V) (ovl : Bool) (o : Nat) (cv : CValH) (usL : List Handle) :
    ConLecheX86.F2.Prove.F5c.LPArgs V where
  st := x.st
  img := x.img
  vi := x.vi
  L := { xb := cB x.e ovl, xws := cW x.e ovl,
         ks := .ext (2 * fld ((cW x.e ovl).getD (o + 1) 0#64) 32 32 + 1), vs := .arena (x.us + 4),
         ksL := cv.lps, vsL := usL }
  n := min cv.lps.length usL.length
  ws := x.ws
  wbase := x.wbase
  gen := x.gen
  lim := x.lim
  lo := x.lo

set_option maxHeartbeats 20000000 in
theorem r_m_of {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RBACode.code k) (cal : RbaCallees V) (hbnd : ILPBnd)
    (x : RbaArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f : Nat) (ovl : Bool) (o b : Nat) :
    (cuts V x R ra t).Region ((rbaC V).Outcome 0 x R ra t) (.m f ovl o b) := by
  xenter hk
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, cv, mI, rP, isK, rules, rl, usL, hrec,
    hfind, hlb, hcx, hdb, hvl, hdi', hsi', hdx'⟩ := hpre
  obtain ⟨hdft, ⟨hP, hdi, hsi0, hdx0, hfit⟩, ⟨hacc, hvacc, hEacc, hwacc, hracc, harea, hspw⟩, hal⟩ := id hF
  obtain ⟨hok, hvok, hrep, ⟨vc, hc⟩, ⟨vcj, hcj⟩, hus, hf64, hdec, hwl, hwb, hsl, hdok, hspl⟩ := id hP
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  obtain ⟨hcl, hcb0, hcbL⟩ := cgeom hrep ovl
  have hLacc := cacc hEacc ovl
  obtain ⟨hcnt0, hlpsb, hoffl, hlpsh, ho6⟩ := crec_lps hrec.2 hcl
  obtain ⟨hcnt, hul32, husb, hustop, hush, hulv⟩ := ls_facts hok hvl
  have hc32 := node_lt hok hc
  have hcj32 := node_lt hok hcj
  have hus32 := node_lt hok (ConLecheX86.Link.node?_of_viewLs hvl)
  obtain ⟨vb, hvb⟩ := live_of_decodeE hdb
  have hb32 := (handle_bounds hok.wf hvb).2
  have hfit32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by have := hfit.2; lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 64) hfit.2
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ConLecheX86.Prove.F5c.ILPTop.pushed3_eq, mcells_eq]
  xrun hk
  xcallRe (ilp_lend cal.ilp) with (lpA x ovl o cv usL)
  case room => exact 8
  case hroom => lia
  case hD => decide
  case hmem =>
    simp only [X86WP.Heap.lendC, ilpOwn, ilpQ, callEntry, Reg64s.get64, Reg64s.set64]
    dsimp only [lpA]
    simp only [ConLecheX86.Prove.F5c.ULoc.own, sepConj_emp]
    rw [h14, h15, hsp, show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; rw [hspN]; lia
  case hdf => exact hdf
  case hargs =>
    have hf2 := hfit.2
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have hnl : min cv.lps.length usL.length ≤ cv.lps.length := Nat.min_le_left _ _
    have hnu : min cv.lps.length usL.length ≤ usL.length := Nat.min_le_right _ _
    refine ⟨⟨hok, hvok, ⟨rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, hwl, hwb, hsl⟩, ⟨hdi', ?_, hdx'⟩, ?_, ?_, ?_⟩
    · show 2 * fld ((cW x.e ovl).getD (o + 1) 0#64) 32 32 + 1 + min cv.lps.length usL.length ≤
        2 * (cW x.e ovl).length
      have : 2 * fld ((cW x.e ovl).getD (o + 1) 0#64) 32 32 + 1 + cv.lps.length ≤ 2 * (cW x.e ovl).length :=
        hlpsb
      lia
    · intro i hi; exact hlpsh i (Nat.lt_of_lt_of_le hi hnl)
    · show x.us + 4 + min cv.lps.length usL.length ≤ x.img.top
      lia
    · intro i hi; exact hush i (Nat.lt_of_lt_of_le hi hnu)
    · intro v hv; exact hulv v (List.mem_of_mem_take hv)
    · show (cB x.e ovl).toNat + 8 * (cW x.e ovl).length ≤ 2 ^ 64
      lia
    · show s.regs.rsi.toBitVec = s.regs.r15.toBitVec + _
      rw [hsi', h15]
    · rw [hcx]; exact hb32
    · rw [hcx]; exact Option.isSome_iff_exists.mp hdb
    · refine ⟨hfit.1, ?_⟩
      show x.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec - 8).toNat
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hacc =>
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨?_, ?_, (by unfold ConLecheX86.Prove.F5c.LPLists.acc; exact ⟨RdOK.of_wr hLacc, True.intro, True.intro⟩),
      hwacc, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img
      rw [h14, h15]; exact hacc
    · show V.acc s.regs.r14.toBitVec x.vi
      rw [h14]; exact hvacc
    · show StackArea x.lo (s.regs.rsp.toBitVec - 8)
      rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact harea.below hfit32
  case hstk =>
    simp only [Reg64s.get64]
    refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hend =>
    intro ra' a' s'' hends hm'
    obtain ⟨hg, h14', h15', hdf', hk'⟩ := hends
    refine Runs.done (Or.inl (rba_exh hg (h14'.trans h14) (h15'.trans h15) hdf' (kept_trans hkept hk') ?_))
    (have h1 := ConLecheX86.Prove.F5c.ILPGo.any_frame hm'; repeat (first | with_reducible exact h1 | replace h1 := ConLecheX86.Prove.F5c.ILPGo.any_absorb h1))
  case hret =>
    intro s' hres2
    simp only [X86WP.Heap.lendC, ilpOwn, ilpQ']
    refine wpS_lend_open fun st' => ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun img' =>
      ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun vi' => ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun gen' =>
      ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun ws' => ConLecheX86.Prove.F5c.ILPTop.wpS_pure1 fun hP' => ?_
    dsimp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64, lpA] at hP' ⊢
    simp only [ConLecheX86.Prove.F5c.ULoc.own, sepConj_emp]
    obtain ⟨hilp, hok', hvok', hvacc', hstep, hwl', hsl'⟩ := hP'
    rw [hcx] at hilp
    have hlv : ConLecheX86.Prove.F5c.LvOK cv.lps usL x.st = true :=
      List.all_eq_true.mpr fun v hv => hulv v (List.mem_of_mem_take hv)
    have hr := hbnd hok.wf2 hlv hdb hilp
    xrun hk
    have hr32 := hr.2
    xcallRe cal.put with (⟨x.rt, img'.us, x.c, x.cj, x.us, s'.regs.rax.toBitVec.toNat, x.xw⟩ : PArgs)
    case room => exact 8
    case hroom => lia
    case hD => decide
    case hmem =>
      rw [put_pre]
      simp only [callEntry, Reg64s.get64, Reg64s.set64, StoreCells2, h14, h15]
      xent
    case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; rw [hspN]; lia
    case hdf => rfl
    case hargs =>
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨zext_toNat hbx hc32, zext_toNat hbp hcj32, zext_toNat h12 hus32, zext_toNat rfl hr32, hc32, hcj32,
        hus32, hr32, hdok, ?_, ?_, hspl⟩
      · show x.c + 4 < img'.us.length
        rw [hstep.1.len]; exact nw_lt hok hc
      · show img'.us.length ≤ 2 ^ 32
        rw [hok'.arena.len]; exact hok'.wf2.cap_le
    case hacc =>
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨?_, hracc, ?_, ?_⟩
      · show WrOK s.regs.r14.toBitVec 4096
        rw [h14]; exact hwS
      · show RdOK s.regs.r15.toBitVec (4 * img'.us.length)
        rw [hstep.1.len, h15]; exact hwB
      · show WrOK (s.regs.r14.toBitVec + 56098816#64) 524288
        rw [h14]; exact hspw
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s2 hres3
      rw [put_post]
      xrun hk
      xend
      have e0 : (s.regs.rsp.toBitVec + 24#64 - t.regs.rsp.toBitVec).toNat = 0 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e1 : (s.regs.rsp.toBitVec + 16#64 - (t.regs.rsp.toBitVec - 8#64)).toNat = 0 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e2 : (s.regs.rsp.toBitVec + 8#64 - (t.regs.rsp.toBitVec - 16#64)).toNat = 0 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e3 : (s.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - 24#64)).toNat = 0 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      simp only [e0, e1, e2, e3, Nat.mul_zero, BitVec.ushiftRight_zero, Int64.ofBitVec_toBitVec]
      have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat =
          s'.regs.rax.toBitVec.toNat := zext_toNat rfl hr32
      refine rba_ret2 st' img' vi' ws' gen' f
        (ConLecheX86.F2.Prove.Kept.ruleNew ⟨x.rt, img'.us, x.c, x.cj, x.us, s'.regs.rax.toBitVec.toNat, x.xw⟩)
        (ConLecheX86.F2.Prove.Kept.wordsNew ⟨x.rt, img'.us, x.c, x.cj, x.us, s'.regs.rax.toBitVec.toNat, x.xw⟩)
        t.regs.r12.toBitVec t.regs.rbp.toBitVec t.regs.rbx.toBitVec hfit32 ?_ rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩
        hkept ?_ ?_
      · show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · refine ⟨hf, hwl', hsl', ?_⟩
        rw [if_neg (by rw [hz]; exact fun h => h rfl)]
        refine ⟨cv, mI, rP, isK, rules, rl, b, usL, hrec.1, hfind, hlb, hvl, ?_, ?_, ?_, hok', hvok', ?_, hstep, ?_, rfl⟩
        · show instLPWTF2 memoAlways x.st cv.lps usL b =
            some ((BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat, st')
          rw [hrax]; exact hilp
        · show 0 < (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat
          rw [hrax]; exact hr.1
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat < 2 ^ 32
          rw [hrax]; exact hr32
        · rw [← h14]; exact hvacc'
        · show _ = ruleNewT x.rt img'.us x.c x.cj x.us (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat
          rw [hrax]; rfl
      · rw [env_eq _ x.e ovl]
        rw [hsp, show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
        simp only [StoreCells2, h14, h15] at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Kept.RBA.Proof
