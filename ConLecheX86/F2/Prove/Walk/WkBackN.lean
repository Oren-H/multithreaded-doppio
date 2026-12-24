import ConLecheX86.F2.Prove.Walk.WkBackL
import ConLecheX86.F2.Prove.Walk.WkBackC
import ConLecheX86.F2.Prove.Walk.WnMemo
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c.ILPTop (wpS_open1 wpS_pure1)
open ConLecheX86.Hand.Kept.WkTab (DoorW doorWords doorCellsE door_in door_acc WkAcc)

namespace ConLecheX86.F2.Prove.Walk.Wn
open ConLecheX86.F2.Prove.Walk.WkBackCode
open ConLecheX86.F2.Prove.Walk.Lr (below16 numTail)
open_if_ns ConLecheX86.F2.Prove.Walk ConLecheX86.Prove.Walk

variable [XHost]

theorem goDC_ret {V : Tables2} {en : BitVec 32} {dm dd : Nat} {y : NArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64)
    (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : dd ≤ 2 ^ 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((goDC V en dm dd).post y t.noMem st.noMem ∗ R))) :
    (goDC V en dm dd).Outcome dd y R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hdd
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

omit [XHost] in
theorem dep32 {b : BitVec 64} (h : b.toNat < satLbr) : BitVec.setWidth 64 (BitVec.setWidth 32 b) = b := by
  have hs : satLbr = 65535 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  lia

omit [XHost] in
theorem dep_ne {b : BitVec 64} (h : b.toNat < satLbr) : BitVec.setWidth 32 b ≠ 4294967295#32 := by
  have hs : satLbr = 65535 := rfl
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  lia

omit [XHost] in
theorem node32 {b : BitVec 64} (h : b.toNat < 2 ^ 32) : BitVec.setWidth 64 (BitVec.setWidth 32 b) = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  lia

def NArgs.again {V : Tables2} (y : NArgs V) (st : Store) (img : StoreImg2) (vi : V.Img) (gen : BitVec 32) (ws : List (BitVec 64)) (c48 : BitVec 64) (n : NumSt) : NArgs V :=
  { y with st := st, img := img, vi := vi, gen := gen, ws := ws, c48 := c48, nst := n }

def keepN {V : Tables2} (y : NArgs V) (B S : BitVec 64) (img : StoreImg2) (vi : V.Img) (gen : BitVec 32) (ws : List (BitVec 64)) (c48 : BitVec 64) : SepProp :=
  StoreCells2 B S img ∗ V.cells S vi ∗ ConLecheX86.F2.Prove.Walk.WalkCellsM S y.toGoArgs gen ws c48

omit [XHost] in
theorem ac_keep (a b c n : SepProp) : a ∗ b ∗ c ∗ n = n ∗ (a ∗ b ∗ c) := by ac_rfl

theorem pre_again {V : Tables2} {dm d : Nat} (y : NArgs V) (st : Store) (img : StoreImg2) (vi : V.Img) (gen : BitVec 32) (ws : List (BitVec 64)) (c48 : BitVec 64) (n : NumSt) (u : MachineData) :
    (goWC V dm d).pre (y.again st img vi gen ws c48 n) u = NumCells u.regs.r14.toBitVec n ∗ keepN y u.regs.r15.toBitVec u.regs.r14.toBitVec img vi gen ws c48 := ac_keep _ _ _ _

def besideN {V : Tables2} (y : NArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (img : StoreImg2) (vi : V.Img) (gen : BitVec 32) (ws : List (BitVec 64)) (c48 : BitVec 64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (keepN y t.regs.r15.toBitVec t.regs.r14.toBitVec img vi gen ws c48 ∗ R)

def ncuts (S B : BitVec 64) (dd : Nat) (c : NumSt) (n : NumSt) (d : DoorW) (e : BitVec 32) (F : SepProp) : Cuts Unit where
  lab _ := "wk_back__num"
  pre _ s := s.regs.rsp.toBitVec = d.sp ∧ s.regs.r13.toBitVec = BitVec.setWidth 64 (numW c.num) ∧ s.regs.r14.toBitVec = S ∧ s.regs.r15.toBitVec = B ∧ s.df = false
  mem _ _ := Satisfies (memRegion (d.sp - BitVec.ofNat 64 dd) dd ∗ (NumCells S n ∗ (doorAt S d e ∗ F)))
  meas _ _ := 0

structure StageN {V : Tables2} (y : NArgs V) (t : MachineData) (st : Store) (img : StoreImg2) (vi : V.Img) (gen : BitVec 32) (ws : List (BitVec 64)) (c : NumSt) : Prop where
  ok : StoreImgOK2 st img
  vok : V.ok st img vi
  vacc : V.acc t.regs.r14.toBitVec vi
  grow : Grow2 y.img img
  wlen : ws.length = aWords
  stamps : ConLecheX86.Prove.Walk.StampsLe gen ws
  args : ArgsDec st y.args y.As
  left : Left y.args y.vs.length y.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat y.st st
  num : c.num = y.nst.num

set_option maxHeartbeats 4000000 in
theorem r_num {V : Tables2} {en : BitVec 32} {dm dd k : Nat} (hk : XInfixAt code_wk_back k) (hwas : (goWC V dm (dd - 16)).Meets (dd - 16) (Kraken.Labels.label! "inst_rev_was_n"))
    {y : NArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {bp : BitVec 64} (hargs : (goDC V en dm dd).args y t.noMem) (hacc : (goDC V en dm dd).acc y t.noMem) (hstk : StackOK dd t) (hdd : dd < 2 ^ 64)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) {stp : Store} {img : StoreImg2} {vi : V.Img} {gen : BitVec 32} {ws : List (BitVec 64)} {c48 : BitVec 64} {c n : NumSt} (hG : StageN y t stp img vi gen ws c)
    (hB : Backed c n) (hen : en.toNat ≤ 1) (i : Unit) :
    (ncuts t.regs.r14.toBitVec t.regs.r15.toBitVec dd c n (doorAtN t bp) en (besideN y R ra t img vi gen ws c48)).Region ((goDC V en dm dd).Outcome dd y (doorCellsE t.regs.r14.toBitVec en ∗ R) ra t) i := by
  xenter hk
  obtain ⟨hsp, h13, h14, h15, hdf⟩ := hpre
  obtain ⟨⟨-, -, hAD, hkn, hk0, htop, hdi, hdec, hsi, hcut, hr13, hn1, -, hwb, -, hnum, -, -, -, hlim, hrsp, hfit, hsh, hdm, hdmr⟩, h16, h16r, -⟩ := id hargs
  obtain ⟨hsacc, -, hwacc, hvals, hwn, hwk⟩ := id hacc
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsacc.1
  have hx := hG.left.ext
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := door_acc hwS
  have hsp' : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := hsp.symm
  have hsi' : t.regs.rbp.toBitVec.toNat < satLbr := hsi
  have hdi' : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := hdi
  have hkey : ∀ N, 1 ≤ N → N < 2 ^ 16 → (BitVec.setWidth 64 (numW N) - t.regs.rbp.toBitVec) <<< 32 - t.regs.rbp.toBitVec * 40503#64 = keyN 0 t.regs.rbp.toBitVec.toNat N :=
    fun N h1 h2 => by
      have h := keyN_again (rbp := t.regs.rbp.toBitVec) hsi' h1 h2 rfl
      rwa [← show numW N = BitVec.ofNat 32 (N * 65536) by unfold numW; rfl] at h
  have hr13' : t.regs.r13.toBitVec = keyN 0 t.regs.rbp.toBitVec.toNat y.nst.num := hr13
  obtain ⟨KP, hKP⟩ : ∃ K, K = keepN y t.regs.r15.toBitVec t.regs.r14.toBitVec img vi gen ws c48 := ⟨_, rfl⟩
  obtain ⟨DT, hDT⟩ : ∃ K : SepProp, K = (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ t.regs.rsp.toBitVec) ∗ ((s.regs.r14.toBitVec + 4024#64) ↦₆₄ bp)) ∗ ((s.regs.r14.toBitVec + 4020#64) ↦₃₂ en) := ⟨_, rfl⟩
  obtain ⟨NT, hNT⟩ : ∃ K, K = numTail s.regs.r14.toBitVec n := ⟨_, rfl⟩
  obtain ⟨RM, hRM⟩ : ∃ K, K = memRegion (s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16) := ⟨_, rfl⟩
  refine wpS_conseq (M' := Satisfies ((memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8) ∗ (((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW n.num) ∗
    ((s.regs.r14.toBitVec + 3928#64) ↦₃₂ BitVec.setWidth 32 t.regs.rbp.toBitVec) ∗ ((s.regs.r14.toBitVec + 3992#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.r14.toBitVec + 4008#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.r14.toBitVec + 4016#64) ↦₃₂ BitVec.setWidth 32 t.regs.rdi.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)) ∗ (RM ∗ NT ∗ DT ∗ KP ∗ R))) (fun m hm => Satisfies.mono (Entails.of_eq ?_) hm) ?_
  · show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ _ = _
    rw [below16 _ (by lia) hdd, hRM, ← hsp', hDT]
    unfold besideN doorAt doorWords doorAtN
    rw [← hKP, ← h14, show NumCells s.regs.r14.toBitVec n = ((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW n.num) ∗ NT by rw [hNT]; rfl]
    ac_rfl
  have k1 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [← hsp']; exact StackOK.wr hstk hdd (j := 8) (n := 8) (by lia) (by lia)
  have k0 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := RdOK.of_wr k1
  have k2 : RdOK s.regs.rsp.toBitVec 8 := by rw [← hsp']; exact StackOK.ret hstk hdd
  xrun hk stops ["wk_back__l"]
  · rename_i he
    exact absurd he (dep_ne hsi')
  rw [dep32 hsi', node32 hdi', h13, hG.num, hkey y.nst.num hn1 hnum.num, hkey n.num hB.one hB.ok.num, ← hr13']
  have e16 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by rw [BitVec.sub_sub]; rfl
  xcallHe hwas with (y.again stp img vi gen ws c48 n) (frame := Fw)
  case Fw =>
    exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((s.regs.r14.toBitVec + 3928#64) ↦₃₂ BitVec.setWidth 32 t.regs.rbp.toBitVec) ∗ ((s.regs.r14.toBitVec + 3992#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.r14.toBitVec + 4008#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.r14.toBitVec + 4016#64) ↦₃₂ BitVec.setWidth 32 t.regs.rdi.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ DT ∗ R
  case hd => lia
  case hmem =>
    rw [pre_again]
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [h15, show keepN y t.regs.r15.toBitVec s.regs.r14.toBitVec img vi gen ws c48 = KP by rw [hKP, h14], show NumCells s.regs.r14.toBitVec n = ((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW n.num) ∗ NT by rw [hNT]; rfl, e16, ← hRM]
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
    rw [← hsp', BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; lia
  case hdf => exact hdf
  case hargs =>
    have hrs : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by
      rw [e16, ← hsp', BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; have : dm + 16 ≤ t.regs.rsp.toBitVec.toNat := h16r; lia
    have h16r' : dm + 16 ≤ t.regs.rsp.toBitVec.toNat := h16r
    have hrsp' : y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + y.lim.toNat := hrsp
    refine ⟨hG.ok, hG.vok, hG.args, hkn, hk0, htop, hdi', decodeE_ext hx hdec, hsi', (lbrCut_ext hx hdec _).trans hcut, rfl, hB.one, hG.wlen, hwb, hG.stamps, hB.ok, hB.inv _ _ _ _ _, hB.wk _ _ _ _ _,
      fun h => absurd h (Nat.ne_of_lt hB.old), hlim, ?_, hfit, ?_, by lia, ?_⟩
    · show y.lim.toNat ≤ (s.regs.rsp.toBitVec - 8#64 - 8).toNat → (s.regs.rsp.toBitVec - 8#64 - 8).toNat + 48 + dm ≤ dd - 16 + y.lim.toNat
      rw [hrs]; intro h; have := hrsp' (by lia); lia
    · exact hsh.ext hAD hx
    · show dm ≤ (s.regs.rsp.toBitVec - 8#64 - 8).toNat
      rw [hrs]; lia
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img ∧ V.acc s.regs.r14.toBitVec vi ∧ _ ∧ _ ∧ WrOK (s.regs.r14.toBitVec + oWn) (8 * wnWords) ∧ WkAcc s.regs.r14.toBitVec
    rw [h14, h15]
    exact ⟨hsacc.of_grow hG.grow, hG.vacc, hwacc, hvals, hwn, hwk⟩
  case hstk =>
    show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8#64 - 8)
    have g1 := hstk.1.sub 0 (dd - 16 + 8) (by lia)
    have g2 := hstk.2.sub 0 (dd - 16 + 8) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 dd + BitVec.ofNat 64 0 = t.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 (dd - 16) by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia] at g1 g2
    rw [e16, ← hsp']
    exact ⟨g1, g2⟩
  case hret =>
    intro s' _
    simp only [goWC]
    rw [← sepConj_assoc]
    refine wpS_open1 fun st' => wpS_open1 fun img' => wpS_open1 fun vi' => wpS_open1 fun gen' => wpS_open1 fun ws' => wpS_open1 fun c2 => wpS_open1 fun n' => wpS_pure1 fun hφ => ?_
    rw [sepConj_assoc]
    show wpS _ _ _ _ (Satisfies (_ ∗ _ ∗ ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ V.cells s.regs.r14.toBitVec vi' ∗ ConLecheX86.F2.Prove.Walk.WalkCellsM s.regs.r14.toBitVec y.toGoArgs gen' ws' c2 ∗
      NumCells s.regs.r14.toBitVec n') ∗ _)))
    obtain ⟨CW, hCW⟩ : ∃ K, K = (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ V.cells s.regs.r14.toBitVec vi' ∗ ConLecheX86.F2.Prove.Walk.WalkCellsM s.regs.r14.toBitVec y.toGoArgs gen' ws' c2 ∗
      NumCells s.regs.r14.toBitVec n') := ⟨_, rfl⟩
    rw [← hCW]
    simp only [Reg64s.get64]
    rw [e16, ← hRM]
    xrun hk
    xend
    have hpost : ∀ u : MachineData, u.regs.rax = s'.regs.rax → CW ⊢ (goDC V en dm dd).post y t.noMem u := fun u hu => by
      rw [hCW, h14, h15]
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := hφ
      have hrose : NumRose en y.nst n' := Or.inr ⟨fun e => by rw [e] at hen; exact absurd hen (by decide), (show n'.num = n.num from p8).trans (by rw [hB.num, hG.num])⟩
      refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right gen' (Entails.sepExists_right ws' (Entails.sepExists_right c2 (Entails.sepExists_right n'
        (pure_intro ⟨?_, p2, p3, ?_, ConLecheX86.F2.Prove.Walk.GoM.grow_trans hG.grow p5, p6, p7, hrose, p9, p10, p11, p12⟩)))))))
      · rw [hu]; exact hG.left.run.symm.trans p1
      · show V.acc t.regs.r14.toBitVec vi'
        rw [← h14]; exact p4
    have hdoor : ((s.regs.r14.toBitVec + 3928#64) ↦₃₂ BitVec.setWidth 32 t.regs.rbp.toBitVec) ∗ ((s.regs.r14.toBitVec + 3992#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.r14.toBitVec + 4008#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.r14.toBitVec + 4016#64) ↦₃₂ BitVec.setWidth 32 t.regs.rdi.toBitVec) ∗ DT ⊢ doorCellsE t.regs.r14.toBitVec en := by
      refine entails_trans (Entails.of_eq ?_) (sepConj_mono_left (door_in t.regs.r14.toBitVec (doorAtN t bp)))
      rw [hDT, h14]
      unfold doorWords doorAtN
      ac_rfl
    refine goDC_ret (t := t) ?_ rfl ⟨rfl, rfl, rfl, rfl, UInt64.toBitVec_inj.mp h14, UInt64.toBitVec_inj.mp h15⟩ Kept.intro (Nat.le_of_lt hdd) ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp']
    · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono (hpost _ rfl) (sepConj_mono_left hdoor)))) ?_
      rw [below16 _ (by lia) hdd, hsp', ← hRM]
      xsep hm
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨hg, h14', h15', hdf', -⟩ := hends
    refine Runs.done (Or.inl (Or.inr ⟨⟨hg, h14'.trans (UInt64.toBitVec_inj.mp h14), h15'.trans (UInt64.toBitVec_inj.mp h15), hdf', Kept.intro⟩, Satisfies.mono ?_ hm'⟩))
    refine entails_trans (Entails.of_eq ?_) (sepConj_mono (entails_anyHeap (anyHeap ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)))
      (sepConj_mono_left (sepConj_mono_left (door_in t.regs.r14.toBitVec (doorAtN t bp)))))
    rw [hDT, h14]
    unfold doorWords doorAtN
    ac_rfl

theorem stage_cells {V : Tables2} (y : NArgs V) (B S : BitVec 64) (c : GoN.St V) :
    GoN.cellsAt (GoN.ofN y) B S c = GoN.MarkLaw y.nst.wk.mark y.lim c.ws ∗ (NumCells S c.ws.nst ∗ keepN y B S c.img c.vi c.ws.gen c.ws.ws c.ws.c48) := by
  show StoreCells2 B S c.img ∗ V.cells S c.vi ∗ GoN.WalkCellsM S (GoN.ofN y) _ c.ws = _
  rw [GoN.cells_shape, GoN.pull_law]
  exact congrArg (fun P => GoN.MarkLaw y.nst.wk.mark y.lim c.ws ∗ P) (ac_keep _ _ _ _)

theorem wkBackN_meets {V : Tables2} {k : Nat} (hk : XInfixAt code_wk_back k) (hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) {dm : Nat} (h16 : 16 ≤ dm)
    (hwas : ∀ dd, (goWC V dm dd).Meets dd (Kraken.Labels.label! "inst_rev_was_n")) (en : BitVec 32) (dd : Nat) : WkBackN V en dm dd := by
  intro y R ra t bp s hargs hacc hstk hdd hal hb
  obtain ⟨hpc, h14, h15, hdf, c, hc, hl, hm⟩ := hb
  have hdm : dm + 16 ≤ dd := hargs.2.1
  have hng : NumGeom t.regs.r14.toBitVec := hargs.2.2.2
  have hmem := hc.memo
  have hnn : c.ws.nst.num = y.nst.num := hmem.2.1.trans (GoN.num_word hargs.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.num)
  have h14' : s.data.regs.r14.toBitVec = t.regs.r14.toBitVec := congrArg UInt64.toBitVec h14
  have h15' : s.data.regs.r15.toBitVec = t.regs.r15.toBitVec := congrArg UInt64.toBitVec h15
  have hG : StageN y t c.st c.img c.vi c.ws.gen c.ws.ws c.ws.nst := ⟨hc.ok, hc.vok, hc.vacc, hc.grow, hc.wlen, hc.stamps, hc.args, hl, hnn⟩
  have hrun := back_runs (S := t.regs.r14.toBitVec) (B := t.regs.r15.toBitVec) (dd := dd) (c := c.ws.nst) (d := doorAtN t bp) (e := en) (F := besideN y R ra t c.img c.vi c.ws.gen c.ws.ws c.ws.c48) hk hcl
    hacc.1.1 hacc.2.2.2.2.2 hacc.2.2.2.2.1 hng hmem.1 (by lia) hdd hal hstk h14' h15' hdf (by
      refine Satisfies.mono ?_ hm
      rw [stage_cells]
      refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (pure_elim fun _ => Entails.refl _)))) ?_
      refine Entails.of_eq ?_
      unfold besideN doorAt
      ac_rfl)
  refine eventually_trans _ _ _ _ hrun fun st h => ?_
  rcases h with ⟨hp, k14, k15, kdf, km⟩ | ⟨n, hn, he, hp, ksp, k13, k14, k15, kdf, km⟩
  · refine Runs.done (pc := st.pc) (s := st.data) (Or.inr ⟨⟨hp, UInt64.toBitVec_inj.mp k14, UInt64.toBitVec_inj.mp k15, kdf, Kept.intro⟩, Satisfies.mono ?_ km⟩)
    unfold besideN
    refine entails_trans (Entails.of_eq ?_) (sepConj_mono (entails_anyHeap (anyHeap ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ keepN y t.regs.r15.toBitVec t.regs.r14.toBitVec c.img c.vi c.ws.gen c.ws.ws c.ws.c48))
      (sepConj_mono_left (sepConj_mono_left (door_in t.regs.r14.toBitVec (doorAtN t bp)))))
    unfold doorAt
    ac_rfl
  · have hr : Runs (Kraken.Labels.label! "wk_back__num") st.data ((goDC V en dm dd).Outcome dd y (doorCellsE t.regs.r14.toBitVec en ∗ R) ra t) :=
      (ncuts t.regs.r14.toBitVec t.regs.r15.toBitVec dd c.ws.nst n (doorAtN t bp) en (besideN y R ra t c.img c.vi c.ws.gen c.ws.ws c.ws.c48)).runs_label
        (fun i => r_num hk (hwas (dd - 16)) hargs hacc hstk hdd hal hG hn he i) () rfl (s := st.data) ⟨ksp, k13, k14, k15, kdf⟩ km
    rw [← hp] at hr
    exact hr

end ConLecheX86.F2.Prove.Walk.Wn
