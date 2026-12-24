import ConLecheX86.F2.Prove.F7.LeafGuardCuts
import ConLecheX86.F2.Prove.F7.LeafGuardPut
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.Hand.Memo.WkLookBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.Leaf.Guard
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB ConLecheX86.Prove.F7.IotaB.Leaf

open_if_ns ConLecheX86.F2.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumAcc NumCells Place IsPlace keyP numW)
open ConLecheX86.F2.Prove.F11 (KWalkCells KDoorAfter)

/-- **A waiting node's children**, by its tag: an application or a binder has them in the units 1 and 2, a free variable and a
projection have one in unit 3, a `let` has the value in unit 3 and the body in unit 6. -/
theorem look_node {st : Store} {img : StoreImg2} (himg : StoreImgOK2 st img) {base h : Handle} (hG : Good st base h)
    (hf : st.hasFV h = true) :
    ∃ T, BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD h 0#32)) = BitVec.ofNat 32 T ∧ T < 256 ∧
      ((5 ≤ T ∧ T ≤ 7 ∧ ∃ f a, img.us.getD (h + 1) 0 = BitVec.ofNat 32 f ∧ img.us.getD (h + 2) 0 = BitVec.ofNat 32 a ∧
          Good st base f ∧ Good st base a) ∨
        (h + 4 ≤ img.us.length ∧ (∃ c, img.us.getD (h + 3) 0 = BitVec.ofNat 32 c ∧ Good st base c) ∧
          (T = 2 ∨ T = 11 ∨ T = 8 ∧ h + 8 ≤ img.us.length ∧
            ∃ b, img.us.getD (h + 6) 0 = BitVec.ofNat 32 b ∧ Good st base b))) := by
  obtain ⟨hd, hu⟩ := hG
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Kept.Fresh.viewE_of_decodeE hd
  obtain ⟨htag, hfld, -, hspan, h32⟩ := live_facts2 himg hv
  have hfit : (Node.e v).fits = true := by
    obtain ⟨ent, hent, hentv⟩ := ConLecheX86.Prove.Kept.Fresh.nodes_of_viewE hv
    have h2 := himg.wf2.fits h ent hent
    rwa [hentv] at h2
  have hfv := hf
  simp only [Store.hasFV, ConLecheX86.Link.hdrD_of_viewE himg.wf hv] at hfv
  have hkid : ∀ c ∈ kids v, (st.decodeE c).isSome = true → Good st base c := fun c hc hdc => ⟨hdc, hu.kid hd hf hv hc⟩
  have hlt : ∀ c, (st.decodeE c).isSome = true → c < 2 ^ 32 := fun c hc => (kid_facts2 himg hc).2.2
  cases v with
  | app f a =>
    obtain ⟨-, -, d1, d2⟩ := ConLecheX86.Prove.Kept.Fresh.dec_bin hv (Or.inl rfl) hd
    exact ⟨5, tagXu htag, by decide, Or.inl ⟨by decide, by decide, f, a, hfld.1, hfld.2, hkid _ (by simp [kids]) d1, hkid _ (by simp [kids]) d2⟩⟩
  | lam f a =>
    obtain ⟨-, -, d1, d2⟩ := ConLecheX86.Prove.Kept.Fresh.dec_bin hv (Or.inr (Or.inl rfl)) hd
    exact ⟨6, tagXu htag, by decide, Or.inl ⟨by decide, by decide, f, a, hfld.1, hfld.2, hkid _ (by simp [kids]) d1, hkid _ (by simp [kids]) d2⟩⟩
  | forallE f a =>
    obtain ⟨-, -, d1, d2⟩ := ConLecheX86.Prove.Kept.Fresh.dec_bin hv (Or.inr (Or.inr rfl)) hd
    exact ⟨7, tagXu htag, by decide, Or.inl ⟨by decide, by decide, f, a, hfld.1, hfld.2, hkid _ (by simp [kids]) d1, hkid _ (by simp [kids]) d2⟩⟩
  | fvar i ty =>
    obtain ⟨-, d1⟩ := ConLecheX86.Prove.Kept.Fresh.dec_fvar hv hd
    have hi : i < 2 ^ 32 := by simpa [Node.fits] using hfit
    rw [units_big rfl] at hspan
    refine ⟨2, tagXu htag, by decide, Or.inr ⟨Nat.le_trans (Nat.add_le_add_left (by simp [Node.words]) h) hspan,
      ⟨ty, (u64At_pack hfld hi (hlt _ d1)).2, hkid _ (by simp [kids]) d1⟩, Or.inl rfl⟩⟩
  | letE t w b =>
    obtain ⟨-, -, -, d1, d2, d3⟩ := ConLecheX86.Prove.Kept.Fresh.dec_let hv hd
    rw [units_big rfl] at hspan
    have h8 : h + 8 ≤ img.us.length := Nat.le_trans (Nat.add_le_add_left (by simp [Node.words]) h) hspan
    exact ⟨8, tagXu htag, by decide, Or.inr ⟨Nat.le_trans (Nat.add_le_add_left (by decide) h) h8,
      ⟨w, (u64At_pack hfld.1 (hlt _ d1) (hlt _ d2)).2, hkid _ (by simp [kids]) d2⟩,
      Or.inr (Or.inr ⟨rfl, h8, b, (u64At_pack hfld.2 (hlt _ d3) (by decide)).1, hkid _ (by simp [kids]) d3⟩)⟩⟩
  | proj sn i e =>
    obtain ⟨-, hsn, -, d1⟩ := ConLecheX86.Prove.Kept.Fresh.dec_proj hv hd
    rw [units_big rfl] at hspan
    refine ⟨11, tagXu htag, by decide, Or.inr ⟨Nat.le_trans (Nat.add_le_add_left (by simp [Node.words]) h) hspan,
      ⟨e, (u64At_pack hfld.1 (Nat.lt_trans hsn h32) (hlt _ d1)).2, hkid _ (by simp [kids]) d1⟩, Or.inr (Or.inl rfl)⟩⟩
  | _ => exact absurd hfv (by simp [hdrOf])

variable [XHost]

/-- The look's state behind a step that takes the next waiting node. -/
theorem LkR.next {x : GuardArgs} {t s : MachineData} {c : NumSt} {ws : List (BitVec 64)} {F : List (BitVec 32)} {i n : Nat}
    (h : LkR x t c ws F i n s) (hin : i < n) (s' : MachineData) (hsi : s'.regs.rsi.toBitVec.toNat = i + 1)
    (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.regs.rbx = s.regs.rbx) (h3 : s'.regs.rbp = s.regs.rbp) (h4 : s'.regs.r13 = s.regs.r13)
    (h5 : s'.regs.r14 = s.regs.r14) (h6 : s'.regs.r15 = s.regs.r15) (h7 : s'.regs.r10 = s.regs.r10) (h8 : s'.regs.r11 = s.regs.r11)
    (h10 : s'.regs.rdx = s.regs.rdx) (h11 : s'.df = s.df) (h12 : Kept t s') : LkR x t c ws F (i + 1) n s' := by
  obtain ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8⟩, hbp, hF, har, hm, hkp, a1, a2, a4, a5, a6, a7⟩ := h
  exact ⟨⟨by rw [h1]; exact c1, by rw [h11]; exact c2, h12, by rw [h4]; exact c4, by rw [h5]; exact c5, by rw [h6]; exact c6,
    by rw [h2]; exact c7, c8⟩, by rw [h3]; exact hbp, hF, har, hm, hkp, by rw [h7]; exact a1, by rw [h8]; exact a2, hsi, by rw [h10]; exact a5, hin, a7⟩

set_option maxHeartbeats 2000000 in
theorem r_look {k : Nat} (hk : XInfixAt code k) (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) (i n : Nat) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.look c ws F i n) := by
  xenter hk
  obtain ⟨hlk, hdi⟩ := hpre
  obtain ⟨hcom, hbp, hF, har, hmarks, hkp, hr10, hr11, hsi, hdx, hin, hn16, hq⟩ := id hlk
  obtain ⟨hsp, hdf, hkept, h13, h14, h15, hbx, hal8, hroom, harea, hargs, hacc⟩ := id hcom
  have hrl := t.regs.rsp.toBitVec.isLt
  have hsbn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 4152 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hwlo := harea.2.2
  have hlole := harea.1
  obtain ⟨hwf0, hvfab, hvbase, hnum, holim, hwlen, hwb, -⟩ := id hargs
  obtain ⟨haccB, -, -, hW, -⟩ := id hacc
  rw [← h15] at haccB
  have hwl : ws.length = aWords := hkp.len.trans hwlen
  have hcx : s.regs.rsi.toBitVec <<< 4 = BitVec.ofNat 64 (16 * i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, hsi, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; lia
  simp only [GMem, BlkCore, QArea]
  rw [← h15]
  xstep 3
  ·
    xcut (.walk1 c ws F)
    · exact ⟨hcom, hbp, hF, har, hmarks, hkp, hr10, n, by lia, hdx, hq⟩
    · simp only [GMem, BlkCore, QArea]
      rw [h15] at hm
      xsep hm
    · lia
  rename_i hlt0
  have hlt : i < n := by
    have h := hlt0
    simp only [BitVec.ult, decide_eq_true_eq, hsi, hdx] at h
    exact h
  obtain ⟨h, hkq, h32q, hG, hfv⟩ := hq i hlt
  obtain ⟨-, hix, h32⟩ := kid_facts2 hwf0 hG.1
  obtain ⟨T, hT, hT256, hkids⟩ := look_node hwf0 hG hfv
  have hi1 : (s.regs.rsi.toBitVec + 1#64).toNat = i + 1 := by
    rw [BitVec.toNat_add, hsi]; simp only [BitVec.toNat_ofNat]; lia
  have hi17 : i < 17 := by lia
  have hqr : RdOK (s.regs.r10.toBitVec + BitVec.ofNat 64 (16 * i) + 12582912#64) 4 := by
    have h := RdOK.of_wr ((q_ok hW hi17).sub 0 4 (by decide))
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← hr10] at h
  have hrdq : ∀ P Fr : SepProp, (P ⊢ (x.wbase ↦₆₄* ws) ∗ Fr) → MemRd (Satisfies P) (s.regs.r10.toBitVec + BitVec.ofNat 64 (16 * i) + 12582912#64) .W32 (BitVec.setWidth 32 (qKey ws i)) :=
    fun P Fr h => by rw [hr10]; exact qrd32 h hwl hi17
  xstep 2
  rw [hcx]
  refine X86WP.wpS_mov (X86WP.OpRdM.of_rm (X86WP.RdM.mem ConLecheX86.F2.Prove.Walk.Wn.Look.addr_one (hrdq _ _ (by xent)) hqr)) X86WP.WrM.reg32 ?_
  xnorm
  have hrc : (BitVec.setWidth 64 (BitVec.setWidth 32 (qKey ws i))).toNat = h := by
    rw [hkq, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  generalize BitVec.setWidth 64 (BitVec.setWidth 32 (qKey ws i)) = rc at hrc ⊢
  have hc4 : (rc * 4#64).toNat = 4 * h := by
    rw [BitVec.toNat_mul, hrc]; simp only [BitVec.toNat_ofNat]; lia
  have hidx : (rc * 4#64).toNat / 4 = h := by lia
  have hidx1 : (rc * 4#64 + 4#64).toNat / 4 = h + 1 := by
    rw [BitVec.toNat_add, hc4]; simp only [BitVec.toNat_ofNat]; lia
  have hidx2 : (rc * 4#64 + 8#64).toNat / 4 = h + 2 := by
    rw [BitVec.toNat_add, hc4]; simp only [BitVec.toNat_ofNat]; lia
  xrun hk
  ·
    rename_i hc
    rw [hrc, hT] at hc
    have hTn : T < 5 := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hc
      lia
    rcases hkids with ⟨h5, -⟩ | ⟨hl4, ⟨u, hcu, hcG⟩, -⟩
    · lia
    xcut (.fvar c ws F h u 0 (i + 1) n)
    · exact ⟨hlk.next hlt _ hi1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hkept, ⟨hdi, Or.inl rfl⟩, hrc, h32, hl4, hcu, hcG⟩
    · simp only [GMem, BlkCore, QArea]
      rw [h15] at hm
      xsep hm
    · lia
  ·
    rename_i hc5 hc7
    rw [hrc, hT] at hc7
    have hTn : 7 < T := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hc7
      lia
    rcases hkids with ⟨-, h7, -⟩ | ⟨hl4, hcc, hTT⟩
    · lia
    xcut (.more c ws F h T (i + 1) n)
    · refine ⟨hlk.next hlt _ hi1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hkept, hdi, hrc, h32, ?_, hl4, hcc, ?_⟩
      · show BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD rc.toNat 0#32)) = BitVec.ofNat 32 T
        rw [hrc, hT]
      · rcases hTT with h2 | h11 | h8
        · lia
        · exact Or.inl h11
        · exact Or.inr h8
    · simp only [GMem, BlkCore, QArea]
      rw [h15] at hm
      xsep hm
    · lia
  ·
    rename_i hc5 hc7
    rw [hrc, hT] at hc5 hc7
    have hTn : 5 ≤ T ∧ T ≤ 7 := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hc5 hc7
      lia
    rcases hkids with ⟨-, -, f, a, hfu, hau, hfG, haG⟩ | ⟨-, -, hTT⟩
    · xcut (.put c ws F a f (i + 1) n)
      · refine ⟨hlk.next hlt _ hi1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hkept, ⟨?_, Or.inr hfG⟩, ?_, haG⟩
        · show (BitVec.setWidth 64 (x.img.us.getD (rc.toNat + 1) 0#32)).toNat = f
          rw [hrc]; exact unit_val hfu (kid_facts2 hwf0 hfG.1).2.2
        · show (BitVec.setWidth 64 (x.img.us.getD (rc.toNat + 2) 0#32)).toNat = a
          rw [hrc]; exact unit_val hau (kid_facts2 hwf0 haG.1).2.2
      · simp only [GMem, BlkCore, QArea]
        rw [h15] at hm
        xsep hm
      · simp only [left]; split <;> lia
    · rcases hTT with h | h | ⟨h, -⟩ <;> lia

set_option maxHeartbeats 2000000 in
theorem r_more {k : Nat} (hk : XInfixAt code k) (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) (h T i n : Nat) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.more c ws F h T i n) := by
  xenter hk
  obtain ⟨hlk, hdi, hrc, h32, hrax, hl4, ⟨u, hcu, hcG⟩, hTT⟩ := hpre
  obtain ⟨hcom, hbp, hF, har, hmarks, hkp, hr10, hr11, hsi, hdx, hin, hn16, hq⟩ := id hlk
  obtain ⟨hsp, hdf, hkept, h13, h14, h15, hbx, hal8, hroom, harea, hargs, hacc⟩ := id hcom
  obtain ⟨hwf0, hvfab, hvbase, hnum, holim, hwlen, hwb, -⟩ := id hargs
  obtain ⟨haccB, -, -, hW, -⟩ := id hacc
  rw [← h15] at haccB
  have hc4 : (s.regs.rcx.toBitVec * 4#64).toNat = 4 * h := by
    rw [BitVec.toNat_mul, hrc]; simp only [BitVec.toNat_ofNat]; lia
  have hidx6 : (s.regs.rcx.toBitVec * 4#64 + 24#64).toNat / 4 = h + 6 := by
    rw [BitVec.toNat_add, hc4]; simp only [BitVec.toNat_ofNat]; lia
  simp only [GMem, BlkCore, QArea]
  rw [← h15]
  xstep 3
  ·
    xcut (.fvar c ws F h u 0 i n)
    · exact ⟨hlk, ⟨hdi, Or.inl rfl⟩, hrc, h32, hl4, hcu, hcG⟩
    · simp only [GMem, BlkCore, QArea]
      rw [h15] at hm
      xsep hm
    · lia
  ·
    rename_i hc
    rw [hrax] at hc
    rcases hTT with rfl | ⟨rfl, hl8, b, hbu, hbG⟩
    · exact absurd hc (by decide)
    xrun hk
    xcut (.fvar c ws F h u b i n)
    · refine ⟨hlk, ⟨?_, Or.inr hbG⟩, hrc, h32, hl4, hcu, hcG⟩
      show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rcx.toBitVec.toNat + 6) 0#32)).toNat = b
      rw [hrc]; exact unit_val hbu (kid_facts2 hwf0 hbG.1).2.2
    · simp only [GMem, BlkCore, QArea]
      rw [h15] at hm
      xsep hm
    · lia

set_option maxHeartbeats 2000000 in
theorem r_fvar {k : Nat} (hk : XInfixAt code k) (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) (h u q i n : Nat) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.fvar c ws F h u q i n) := by
  xenter hk
  obtain ⟨hlk, hdi, hrc, h32, hl4, hcu, hcG⟩ := hpre
  obtain ⟨hcom, hbp, hF, har, hmarks, hkp, hr10, hr11, hsi, hdx, hin, hn16, hq⟩ := id hlk
  obtain ⟨hsp, hdf, hkept, h13, h14, h15, hbx, hal8, hroom, harea, hargs, hacc⟩ := id hcom
  obtain ⟨hwf0, hvfab, hvbase, hnum, holim, hwlen, hwb, -⟩ := id hargs
  obtain ⟨haccB, -, -, hW, -⟩ := id hacc
  rw [← h15] at haccB
  have hc4 : (s.regs.rcx.toBitVec * 4#64).toNat = 4 * h := by
    rw [BitVec.toNat_mul, hrc]; simp only [BitVec.toNat_ofNat]; lia
  have hidx3 : (s.regs.rcx.toBitVec * 4#64 + 12#64).toNat / 4 = h + 3 := by
    rw [BitVec.toNat_add, hc4]; simp only [BitVec.toNat_ofNat]; lia
  simp only [GMem, BlkCore, QArea]
  rw [← h15]
  xrun hk
  xcut (.put c ws F u q i n)
  · refine ⟨hlk, hdi, ?_, hcG⟩
    show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rcx.toBitVec.toNat + 3) 0#32)).toNat = u
    rw [hrc]; exact unit_val hcu (kid_facts2 hwf0 hcG.1).2.2
  · simp only [GMem, BlkCore, QArea]
    rw [h15] at hm
    xsep hm
  · simp only [left]; split <;> lia

end ConLecheX86.F2.Prove.F7.IotaB.Leaf.Guard
