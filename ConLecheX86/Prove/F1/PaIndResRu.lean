import ConLecheX86.Prove.F1.PaIndResCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
  ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem)

namespace ConLecheX86.Prove.F1.PaIndRes

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Apply

variable [XHost]

omit [XHost] in
theorem rws_blk {x : Args} (L : Layout x) {k u : Nat} (hk : k < x.rcs.length) (hu : u < rcnt x k) :
    ((RWs x k u).drop (rbase x k + 4 * u)).take 4 = (x.RW.drop (rbase x k + 4 * u)).take 4 := by
  refine sel_window_eq (fun j hj => ⟨fun h => ?_, fun h => ?_⟩)
  · have e : rbase x k + 4 * u + (j - (rbase x k + 4 * u)) = j := by unfold win at hj; omega
    have := (rnmask_at L hk hu (kr := k) (ku := u) (f := j - (rbase x k + 4 * u)) (by unfold win at hj; omega)).1
      (by rw [e]; exact h)
    unfold rdone at this; omega
  · have e : rbase x k + 4 * u + (j - (rbase x k + 4 * u)) = j := by unfold win at hj; omega
    have := (remask_at L hk hu (kr := k) (ku := u) (f := j - (rbase x k + 4 * u)) (by unfold win at hj; omega)).1
      (by rw [e]; exact h)
    unfold rdone at this; omega

omit [XHost] in
theorem rws_mem {x : Args} (L : Layout x) {k u : Nat} (hk : k < x.rcs.length) (hu : u < rcnt x k)
    (hlen : rbase x k + 4 * rcnt x k ≤ x.RW.length) :
    (x.rb ↦₆₄* RWs x k (u + 1)) = ((x.rb + BitVec.ofNat 64 (8 * (rbase x k + 4 * u))) ↦₆₄*
      ((((x.RW.drop (rbase x k + 4 * u)).take 4).set 1 (rsN x (x.RW.getD (rbase x k + 4 * u + 1) 0#64))).set 3
        (rsE x (x.RW.getD (rbase x k + 4 * u + 3) 0#64)))) ∗ holes x.rb (RWs x k u) (rbase x k + 4 * u) 4 := by
  have hl : (RWs x k u).length = x.RW.length := sel_length
  have hA : ((RWs x k u).take (rbase x k + 4 * u)).length = rbase x k + 4 * u := by rw [List.length_take]; omega
  have hW : (((RWs x k u).drop (rbase x k + 4 * u)).take 4).length = 4 := by
    rw [List.length_take, List.length_drop]; omega
  have e : RWs x k (u + 1) = (RWs x k u).take (rbase x k + 4 * u) ++
      ((((x.RW.drop (rbase x k + 4 * u)).take 4).set 1 (rsN x (x.RW.getD (rbase x k + 4 * u + 1) 0#64))).set 3
        (rsE x (x.RW.getD (rbase x k + 4 * u + 3) 0#64))) ++ (RWs x k u).drop (rbase x k + 4 * u + 4) := by
    rw [← rws_blk L hk hu, win_set _ _ _ _ 3 _ hA (by rw [List.length_set]; omega),
      win_set _ _ _ _ 1 _ hA (by omega), win_whole, RWs, RWs, sel_set_M, sel_set_N (fun h => by
        rcases h with h | h
        · exact absurd ((rnmask_at L hk hu (kr := k) (ku := u) (f := 3) (by omega)).1 h).2 (by decide)
        · omega)]
    exact sel_congr (fun j _ => rnmask_succ_u hk hu j) (fun j _ => remask_succ_u hk hu j)
  have hW' : ((((x.RW.drop (rbase x k + 4 * u)).take 4).set 1 (rsN x (x.RW.getD (rbase x k + 4 * u + 1) 0#64))).set 3
      (rsE x (x.RW.getD (rbase x k + 4 * u + 3) 0#64))).length = 4 := by
    simp only [List.length_set, List.length_take, List.length_drop]; omega
  rw [e, win_join _ _ _ _ _ (by omega) hW']

omit [XHost] in
theorem RWs_next (x : Args) (k : Nat) : RWs x (k + 1) 0 = RWs x k (rcnt x k) :=
  sel_congr (fun j _ => rnmask_next k j) (fun j _ => remask_next k j)

set_option maxHeartbeats 4000000 in
theorem r_ru {k0 : Nat} (hk : XInfixAt code k0) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (k u : Nat) : (cuts x R ra t).Region (iresC.Outcome 32 x R ra t) (.ru k u) := by
  xenter hk
  obtain ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl, huR, hD, hbx, hbp, hdx, hsi, h10,
    h11, hr8, hr9⟩ := hpre
  have hargs0 := hargs
  obtain ⟨hLRl, hL2, hL3, hL4, hL5, hL6, hL7, hT, hC, hR, hU, hLay, hnm, hex, hcap, hiw, hlw, hrw⟩ := hargs0
  have hacc0 := hacc
  obtain ⟨hS, hNM, hEX, hLR, hIB, hLB, hRB⟩ := hacc0
  rw [← h14] at hS
  rw [← h11] at hNM
  rw [← hr9] at hEX
  have hcl := hnm.len
  have hcle := hex.len
  have hlen := hR.1
  obtain ⟨hcU, offU, hpU, hlU, -⟩ := hU k hkl
  have hpU' : x.iw (x.or + 15 * k + 12) = x.rb + BitVec.ofNat 64 (8 * offU) := hpU
  have hoU : rbase x k = offU := by
    show x.offR (x.iw (x.or + 15 * k + 12)) = offU
    rw [hpU']; exact offR_eq hlU hrw
  have hcU' : rcnt x k = x.rcs[k].rules.length := hcU
  have hlenR : rbase x k + 4 * rcnt x k ≤ x.RW.length := by rw [hoU, hcU']; exact hlU
  have hrc64 : rcnt x k < 2 ^ 64 := (x.iw (x.or + 15 * k + 13)).isLt
  simp only [LoopMem, Cells, IdCells]
  rw [← h14, ← h12, ← h11, ← hr9]
  by_cases huu : u = rcnt x k
  · subst huu
    have hsi0 : s.regs.rsi.toBitVec = 0#64 := by rw [hsi, Nat.sub_self]
    have F := fun (_ : Unit) => And.intro hsp <| And.intro h12 <| And.intro h13 <| And.intro h14 <| And.intro h15 <|
      And.intro hdf <| And.intro hkept <| And.intro hargs <| And.intro hacc <| And.intro hstk <| And.intro hal <|
      And.intro hD <| And.intro hbx <| And.intro hbp <| And.intro h11 <| And.intro hr9 <| And.intro hlen <|
      And.intro hiw hrc64
    clear hsp h12 h13 h14 h15 hdf hkept hargs hacc hstk hal hD hbx hbp h11 hr9 hlen hiw hrc64 huR hdx hsi h10 hr8
      hLRl hL2 hL3 hL4 hL5 hL6 hL7 hT hC hR hU hLay hnm hex hcap hlw hrw hLR hIB hLB hRB hcl hcle hcU hpU
      hlU hpU' hoU hcU' hlenR
    xstep 3
    rotate_left
    · exfalso; rename_i hb; simp [hsi0] at hb
    clear hsi0
    xrun hk
    xcut (.rc (k + 1))
    · obtain ⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal, hD, hbx, hbp, h11, hr9, hlen, hiw,
        hrc64⟩ := F ()
      refine ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl, Done.snext hD, ?_, ?_⟩
      · rw [hbx]; exact add_ofNat8 _ _ _ _ (by omega)
      · rw [hbp, dec_ofNat (by omega) (by omega)]; congr 1
    · obtain ⟨-, h12, -, h14, -, -, -, -, -, -, -, -, -, -, h11, hr9, -⟩ := F ()
      rw [RWs_next]
      simp only [LoopMem, Cells, IdCells]
      rw [← h14, ← h12, ← h11, ← hr9]
      xsep hm
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrc64⟩ := F ()
      omega
  · have hul : u < rcnt x k := by omega
    have hsi0 : s.regs.rsi.toBitVec ≠ 0#64 := by
      rw [hsi]; intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this; omega
    have hq : rbase x k + 4 * u + 4 ≤ (RWs x k u).length := by rw [RWs, sel_length]; omega
    rw [win_split x.rb (RWs x k u) (rbase x k + 4 * u) 4 hq, ← hdx, rws_blk hLay hkl hul]
    obtain ⟨blk, hblk⟩ : ∃ b, b = (x.RW.drop (rbase x k + 4 * u)).take 4 := ⟨_, rfl⟩
    rw [← hblk]
    have hbl : blk.length = 4 := by
      rw [hblk, List.length_take, List.length_drop]; omega
    have hbR : WrOK s.regs.rdx.toBitVec 32 := by
      rw [hdx]; exact hRB.sub _ _ (by omega)
    have hb : ∀ f, f < 4 → blk.getD f 0#64 = x.RW.getD (rbase x k + 4 * u + f) 0#64 := fun f hf => by
      rw [hblk]; exact getD_win hf
    have F := fun (_ : Unit) => And.intro hsp <| And.intro h12 <| And.intro h13 <| And.intro h14 <| And.intro h15 <|
      And.intro hdf <| And.intro hkept <| And.intro hargs <| And.intro hacc <| And.intro hstk <| And.intro hal <|
      And.intro huR <| And.intro hD <| And.intro hbx <| And.intro hbp <| And.intro hdx <| And.intro hsi <|
      And.intro h10 <| And.intro h11 <| And.intro hr8 <| And.intro hr9 <| And.intro hrc64 <| And.intro hLay <|
      And.intro hlenR <| And.intro hblk hb
    have G := And.intro hbl <| And.intro hcl <| And.intro hcle hcap
    clear hsp h12 h13 h14 h15 hdf hkept hargs hacc hstk hal huR hD hbx hbp hdx hsi h10 h11 hr8 hr9 hrc64 hLay hlenR
      hblk hb hLRl hL2 hL3 hL4 hL5 hL6 hL7 hT hC hR hU hnm hex hcap hiw hlw hrw hLR hIB hLB hRB hcl hcle
      hlen hcU hpU hlU hpU' hoU hcU' hbl hq huu
    xrun hk
    · obtain ⟨-, -, -, h14, h15, hdf, hkept, -⟩ := F ()
      xend; simp only [← SepProp.sepConj_assoc] at hm
      exact Or.inr ⟨⟨GiveUp.decline, h14, h15, hdf, hkept⟩, end_left hm⟩
    · obtain ⟨-, -, -, h14, h15, hdf, hkept, -⟩ := F ()
      xend; simp only [← SepProp.sepConj_assoc] at hm
      exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, end_left hm⟩
    have hsh : blk.getD 2 0#64 >>> 32 = 0#64 := by assumption
    have hn1 : (blk.getD 1 0#64).toNat < x.m.cap := by
      have h : (blk.getD 1 0#64).ult s.regs.r10.toBitVec = true := by assumption
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h10, -⟩ := F ()
      rw [h10] at h
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
    have hi4 : ((blk.getD 1 0#64) * 4#64).toNat = 4 * (blk.getD 1 0#64).toNat := PaLps.mul4_toNat (by omega)
    have G1 := And.intro hn1 hi4
    clear hn1 hi4
    xrun hk
    · obtain ⟨-, -, -, h14, h15, hdf, hkept, -⟩ := F ()
      xend; simp only [← SepProp.sepConj_assoc] at hm
      exact Or.inr ⟨⟨GiveUp.reject, h14, h15, by first | exact hdf | rfl, hkept⟩, end_left hm⟩
    all_goals have hz4 := bnd_of G1.2 G1.1 (by assumption)
    · obtain ⟨-, -, -, h14, h15, hdf, hkept, -⟩ := F ()
      xend; simp only [← SepProp.sepConj_assoc] at hm
      exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, end_left hm⟩
    have hs3 : ∀ v, (blk.set 1 v).getD 3 0#64 = blk.getD 3 0#64 := fun v => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set]; simp
    rw [hs3]
    have hn2 : (blk.getD 3 0#64).toNat < x.m.cap := by
      have h : ((blk.set 1 (BitVec.setWidth 64 (x.m.nm.cells.getD (BitVec.toNat (blk.getD 1 0#64 * 4#64) / 4)
        0#32))).getD 3 0#64).ult s.regs.r8.toBitVec = true := by assumption
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr8, -⟩ := F ()
      rw [hs3, hr8] at h
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
    have hi5 : ((blk.getD 3 0#64) * 4#64).toNat = 4 * (blk.getD 3 0#64).toNat := PaLps.mul4_toNat (by omega)
    have G2 := And.intro hn2 hi5
    clear hn2 hi5
    xrun hk
    · obtain ⟨-, -, -, h14, h15, hdf, hkept, -⟩ := F ()
      xend; simp only [← SepProp.sepConj_assoc] at hm
      exact Or.inr ⟨⟨GiveUp.reject, h14, h15, by first | exact hdf | rfl, hkept⟩, end_left hm⟩
    all_goals have hz5 := bnd_of G2.2 G2.1 (by assumption)
    obtain ⟨hn1, hi4⟩ := G1
    obtain ⟨hn2, hi5⟩ := G2
    xcut (.ru k (u + 1))
    · obtain ⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal, huR, hD, hbx, hbp, hdx, hsi, h10, h11,
        hr8, hr9, hrc64, hLay, hlenR, hblk, hb⟩ := F ()
      refine ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl, hul,
        Done.sru hD hkl hul (by rw [← hb 1 (by omega)]; exact hz4) (by rw [← hb 3 (by omega)]; exact hz5)
          (by rw [← hb 2 (by omega)]; exact shr32_lt hsh), hbx, hbp, ?_, ?_, h10, h11, hr8, hr9⟩
      · rw [hdx]; exact add_ofNat8 _ _ _ _ (by omega)
      · rw [hsi, dec_ofNat (by omega) (by omega)]; congr 1
    · obtain ⟨-, h12, -, h14, -, -, -, -, -, -, -, -, -, -, -, hdx, -, -, h11, -, hr9, -, hLay, hlenR, hblk, hb⟩ := F ()
      have hv1 : BitVec.setWidth 64 (x.m.nm.cells.getD (BitVec.toNat (blk.getD 1 0#64 * 4#64) / 4) 0#32) =
          rsN x (x.RW.getD (rbase x k + 4 * u + 1) 0#64) := by
        rw [hi4, show 4 * (blk.getD 1 0#64).toNat / 4 = (blk.getD 1 0#64).toNat by omega, hb 1 (by omega)]
        rfl
      have hv2 : BitVec.setWidth 64 (x.m.ex.cells.getD (BitVec.toNat (blk.getD 3 0#64 * 4#64) / 4) 0#32) =
          rsE x (x.RW.getD (rbase x k + 4 * u + 3) 0#64) := by
        rw [hi5, show 4 * (blk.getD 3 0#64).toNat / 4 = (blk.getD 3 0#64).toNat by omega, hb 3 (by omega)]
        rfl
      rw [hv1, hv2, hblk] at hm
      simp only [LoopMem, Cells, IdCells]
      rw [← h14, ← h12, ← h11, ← hr9, rws_mem hLay hkl hul hlenR, ← hdx]
      xsep hm
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrc64, -⟩ := F ()
      omega

end ConLecheX86.Prove.F1.PaIndRes
