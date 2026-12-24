import ConLecheX86.Prove.F11.Blk.CrecCuts
import ConLecheX86.Prove.F11.Blk.CrecRRecFacts

open Kraken.X64

set_option linter.unusedSectionVars false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open X86WP.Loop
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.Store (pack fld)
open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK ListAt listWords crecSize c5Of kindOf tableAt
  tableWords AgreeBelow)
open ConLecheX86.Prove.Env.Halves (halves join32)
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.CrecMakeCode

namespace ConLecheX86.Prove.F11.Blk.CrecAny

namespace RLps

theorem mul4_ofNat (v : BitVec 64) : v * 4#64 = BitVec.ofNat 64 (4 * v.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_comm]

theorem cntW_lt (ws : List (BitVec 64)) : cntW ws < 2 ^ 32 := by
  unfold cntW; exact BitVec.isLt _

theorem listOut_length (ws : List (BitVec 64)) (h : cntW ws + 1 ≤ 2 * ws.length) :
    (listOut ws).length = 2 * ((cntW ws + 2) / 2) := by
  unfold listOut
  split <;> simp only [List.length_append, List.length_take, ConLecheX86.Prove.Env.Halves.length_halves,
    List.length_cons, List.length_nil] <;> omega

theorem outA_lps (x : CmE) (ar : Bool) (g : CmG) : ∃ R, outA x ar g = listOut g.lw ++ R := by
  unfold outA tailOut
  split
  · exact ⟨listOut g.aw ++ listOut g.cw ++ (if hasTab x ar then tabOut g else []),
      by simp only [List.append_assoc]⟩
  · split
    · exact ⟨rulesOut g (nRul x) (fireOff x g (oA x ar)) ++ (if hasFire x then fireOut g else []),
        by simp only [List.append_assoc]⟩
    · exact ⟨[], by simp⟩

theorem frA_length (x : CmE) (ar : Bool) : (frA x ar).length = 2 * ((wsA x ar).length - (oA x ar + 6)) := by
  simp only [frA, ConLecheX86.Prove.Env.Halves.length_halves, List.length_drop]

theorem szA_ge (x : CmE) (ar : Bool) (g : CmG) : 6 + (cntW g.lw + 2) / 2 ≤ szA x ar g := by
  simp only [szA, szOf, lw2]; omega

theorem restA_length (x : CmE) (ar : Bool) (g : CmG) (b j : Nat) (h1 : b + j ≤ (outA x ar g).length)
    (h2 : b + j ≤ (frA x ar).length) : (restA x ar g b j).length = (frA x ar).length - b := by
  simp only [restA, List.length_append, List.length_take, List.length_drop]; omega

theorem listOut_getD (ws : List (BitVec 64)) (h : cntW ws + 1 ≤ 2 * ws.length) (j : Nat) (hj : j ≤ cntW ws) :
    (listOut ws).getD j 0#32 = (halves ws).getD j 0#32 := by
  unfold listOut
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp only [List.length_take, ConLecheX86.Prove.Env.Halves.length_halves]; omega),
    List.getElem?_take, if_pos (by omega)]

theorem listOut_pad (ws : List (BitVec 64)) (h : cntW ws + 1 ≤ 2 * ws.length) (he : cntW ws % 2 = 0) :
    (listOut ws).getD (cntW ws + 1) 0#32 = 0#32 := by
  unfold listOut
  have hl : ((halves ws).take (cntW ws + 1)).length = cntW ws + 1 := by
    simp only [List.length_take, ConLecheX86.Prove.Env.Halves.length_halves]; omega
  simp only [List.getD_eq_getElem?_getD]
  rw [if_pos he, List.getElem?_append_right (by omega), hl, Nat.sub_self]
  rfl

theorem outA_getD (x : CmE) (ar : Bool) (g : CmG) (j : Nat) (hj : j < (listOut g.lw).length) :
    (outA x ar g).getD j 0#32 = (listOut g.lw).getD j 0#32 := by
  obtain ⟨R, hR⟩ := outA_lps x ar g
  rw [hR]; simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left hj]

variable [XHost]

theorem kindB_toNat (x : CmE) : kindB x = (BitVec.setWidth 8 (dwW x 0)).toNat := by
  simp only [kindB, BitVec.toNat_setWidth]

theorem kind_ne {x : CmE} {c : Nat} (hc : c < 256) (h : (BitVec.setWidth 8 (dwW x 0) == BitVec.ofNat 8 c) = false) :
    kindB x ≠ c := by
  intro he
  rw [kindB_toNat] at he
  have : BitVec.setWidth 8 (dwW x 0) = BitVec.ofNat 8 c := by
    apply BitVec.eq_of_toNat_eq; rw [he, BitVec.toNat_ofNat]; omega
  rw [this] at h; simp at h

theorem kind_eq {x : CmE} {c : Nat} (hc : c < 256) (h : BitVec.setWidth 8 (dwW x 0) = BitVec.ofNat 8 c) :
    kindB x = c := by
  rw [kindB_toNat, h, BitVec.toNat_ofNat]; omega

theorem hdr_ctor (x : CmE) (ar : Bool) (g : CmG) (h4 : kindB x ≠ 4) (h6 : kindB x ≠ 6) :
    (((hLps x ar g).set 2 (BitVec.setWidth 64 (BitVec.setWidth 32 (dwW x 1 >>> 32)) |||
        BitVec.setWidth 64 (BitVec.setWidth 32 (dwW x 4)) <<< 32)).set 4 0#64).set 5 0#64 = hFin x ar g := by
  have e2 : (BitVec.setWidth 64 (BitVec.setWidth 32 (dwW x 1 >>> 32)) |||
      BitVec.setWidth 64 (BitVec.setWidth 32 (dwW x 4)) <<< 32) = hdrW x ar g 2 := by
    have hd : hdrW x ar g 2 = pack ((dwW x 1).toNat / 2 ^ 32) ((dwW x 4).toNat % 2 ^ 32) := by
      simp only [hdrW, hdrOut, h4, h6, or_self, if_false, List.getD_cons_succ, List.getD_cons_zero]
    rw [hd]
    have h1 := (dwW x 1).isLt
    refine ConLecheX86.Prove.Env.InstallCv.or_shl_pack' ?_ ?_ (by omega)
    · rw [ConLecheX86.Prove.Env.InstallCv.zext32_toNat, Nat.mod_mod]
    · rw [ConLecheX86.Prove.Env.InstallCv.zext32_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      omega
  have e4 : hdrW x ar g 4 = 0#64 := by
    simp only [hdrW, hdrOut, h4, h6, if_false, List.getD_cons_succ, List.getD_cons_zero]
  have hb : hasTab x ar = false := by simp [hasTab, h4]
  have e5 : hdrW x ar g 5 = 0#64 := by
    simp only [hdrW, hdrOut, hb, Bool.false_eq_true, if_false, List.getD_cons_succ, List.getD_cons_zero]
  simp only [hLps, hFin, List.set, e2, e4, e5]

theorem lps_split (x : CmE) (ar : Bool) (g : CmG) (a : BitVec 64) (n : Nat) (hn : n ≤ (outA x ar g).length) :
    (a ↦₃₂* restA x ar g 0 n) =
      (a ↦₃₂* (outA x ar g).take n) ∗ ((a + BitVec.ofNat 64 (4 * n)) ↦₃₂* restA x ar g n 0) := by
  have : restA x ar g 0 n = (outA x ar g).take n ++ restA x ar g n 0 := by simp [restA]
  rw [this, WordList.words32_append, List.length_take, Nat.min_eq_left hn]

theorem outA_ctor (x : CmE) (ar : Bool) (g : CmG) (h4 : kindB x ≠ 4) (h6 : kindB x ≠ 6) :
    outA x ar g = listOut g.lw := by
  simp only [outA, tailOut, h4, h6, if_false]

theorem restA_set (x : CmE) (ar : Bool) (g : CmG) (b j : Nat) (h1 : b + j < (outA x ar g).length)
    (h2 : b + j < (frA x ar).length) :
    (restA x ar g b j).set j ((outA x ar g).getD (b + j) 0#32) = restA x ar g b (j + 1) := by
  have e : (outA x ar g).getD (b + j) 0#32 = ((outA x ar g).drop b).getD j 0#32 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have := ConLecheX86.Prove.Env.InstallCv.set_step ((outA x ar g).drop b) ((frA x ar).drop b) j 0#32
    (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega)
  simp only [List.drop_drop] at this
  unfold restA
  rw [e, this]

theorem restA_set0 (x : CmE) (ar : Bool) (g : CmG) (j : Nat) (h1 : j < (outA x ar g).length)
    (h2 : j < (frA x ar).length) :
    (restA x ar g 0 j).set j ((outA x ar g).getD j 0#32) = restA x ar g 0 (j + 1) := by
  have := restA_set x ar g 0 j (by omega) (by omega)
  rwa [Nat.zero_add] at this

theorem restA_setv (x : CmE) (ar : Bool) (g : CmG) (j : Nat) (v : BitVec 32) (hv : (outA x ar g).getD j 0#32 = v)
    (h1 : j < (outA x ar g).length) (h2 : j < (frA x ar).length) :
    (restA x ar g 0 j).set j v = restA x ar g 0 (j + 1) := by
  rw [← hv]; exact restA_set0 x ar g j h1 h2

theorem wsA_cap (x : CmE) (ar : Bool) (g : CmG) (t : MachineData) (hfx : Fx x ar g t) :
    (wsA x ar).length < 2 ^ 32 := by
  have hroom := hfx.1.2.2.2.2.1
  cases ar
  · have := hroom.2.1; simp only [wsA, aWords, cOvlRecW] at this ⊢; omega
  · exact hroom.2.1

theorem outA_len (x : CmE) (ar : Bool) (g : CmG) (t : MachineData) (hfx : Fx x ar g t) :
    (outA x ar g).length = 2 * (szA x ar g - 6) := by
  obtain ⟨-, -, hsrc, -⟩ := hfx
  exact tailOut_length' x ar g _ ⟨hsrc.2.2.2.1, fun h4 => ⟨(hsrc.2.2.2.2.1 h4).2.1, (hsrc.2.2.2.2.1 h4).2.2.2.1,
    fun ht => ((hsrc.2.2.2.2.1 h4).2.2.2.2 ht).2⟩,
    fun h6 hf => ⟨((hsrc.2.2.2.2.2 h6).2 hf).2.1, ((hsrc.2.2.2.2.2 h6).2 hf).2.2⟩⟩

theorem hdr_ind (x : CmE) (ar : Bool) (g : CmG) (hk4 : kindB x = 4) :
    ((hLps x ar g).set 2 (BitVec.setWidth 64 (BitVec.setWidth 32 (dwW x 1 >>> 32)))).set 4
      (X86WP.Heap.putW (((hLps x ar g).set 2 (BitVec.setWidth 64 (BitVec.setWidth 32 (dwW x 1 >>> 32)))).getD 4 0#64)
        0 .W32 (BitVec.setWidth 32 (BitVec.ofNat 64 (offA g (oA x ar))))) = hAll x ar g := by
  have e2 : BitVec.setWidth 64 (BitVec.setWidth 32 (dwW x 1 >>> 32)) = hdrW x ar g 2 := by
    have hd : hdrW x ar g 2 = BitVec.ofNat 64 ((dwW x 1).toNat / 2 ^ 32) := by
      simp only [hdrW, hdrOut, hk4, true_or, if_true, List.getD_cons_succ, List.getD_cons_zero]
    rw [hd]
    apply BitVec.eq_of_toNat_eq
    have h1 := (dwW x 1).isLt
    rw [ConLecheX86.Prove.Env.InstallCv.zext32_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat]
    omega
  simp only [hLps, hAll, List.set, List.getD_cons_succ, List.getD_cons_zero, X86WP.Heap.putW_lo32,
    ConLecheX86.Prove.Env.InstallCv.sw32_ofNat, e2]

theorem off_shr (x : CmE) (ar : Bool) (g : CmG) (n : Nat) (hn : n % 2 = 0)
    (hb : 8 * oA x ar + 48 + 4 * n < 2 ^ 64) :
    (topA x ar + 48#64 + BitVec.ofNat 64 (4 * n) - bA x ar) >>> 3 = BitVec.ofNat 64 (oA x ar + 6 + n / 2) := by
  have e : topA x ar + 48#64 + BitVec.ofNat 64 (4 * n) - bA x ar = BitVec.ofNat 64 (8 * oA x ar + 48 + 4 * n) := by
    simp only [topA, bA, oA] at hb ⊢
    rw [BitVec.add_assoc, BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- **The IND arm**: header word 2 and word 4's low half, the `all` list's count, to the cut
`all`. At its entry the lps list is written (`b = nL`), `r9` after it. -/
theorem ind_exit {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) {n : Nat} {s : MachineData} (hb : Base t s) (hfx : Fx x ar g t) (hft : Fit x ar g s)
    (hdi : s.regs.rdi = t.regs.rdi) (h14 : s.regs.r14 = t.regs.r14) (hk4 : kindB x = 4)
    (h9 : s.regs.r9.toBitVec = topA x ar + 48#64 + BitVec.ofNat 64 (4 * nL g))
    (hn : 16 * ((outA x ar g).length + 1 - nL g) + 12 < n) :
    ExitS (fun a s' => Runs a s' ((cuts x ar g Rf ra t).Tgt (Out x ar Rf ra t) n))
      (Kraken.Labels.label! "ib_crec_make__ind") s (frameM Rf ra (areaM x ar g (hLps x ar g) (nL g) 0 s) s) := by
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrsp8⟩ := hb
  obtain ⟨hfit, hax, h10, hwH, hwT⟩ := hft
  obtain ⟨⟨h14x, harea, hsiD, hdesc, hroom, htop⟩, hacc, ⟨hswD, hdl, hswL, hcntL, hind, hrec⟩, hgok⟩ := id hfx
  obtain ⟨hswA, hcA, hswC, hcC, hT⟩ := hind hk4
  have hol := outA_len x ar g t hfx
  have hcap := wsA_cap x ar g t hfx
  have hD : s.regs.rsi.toBitVec = x.D := by rw [hsi]; exact hsiD
  have d12 : RdFrom x.src (s.regs.rsi.toBitVec + 12#64) .W32 (((dwW x 1) >>> 32).setWidth 32) := by
    rw [hD]; exact (hswD 1 (by omega)).2.2.1
  have d12' := d12.2
  have d32q : RdFrom x.src (s.regs.rsi.toBitVec + 32#64) .W64 (dwW x 4) := by
    rw [hD]; exact (hswD 4 (by omega)).1
  have d32q' := d32q.2
  have a0 : RdFrom x.src (dwW x 4) .W32 ((halves g.aw).getD 0 0#32) := by
    have := srcWords_u32 hswA (j := 0) (by omega)
    simpa using this
  have a0' := a0.2
  have hL6 : (hLps x ar g).length = 6 := rfl
  simp only [frameM, areaM]
  have hLo := listOut_length g.lw hcntL
  obtain ⟨Ro, hRo⟩ := outA_lps x ar g
  have hoL : (outA x ar g).length = (listOut g.lw).length + Ro.length := by rw [hRo, List.length_append]
  have hnL : nL g = 2 * ((cntW g.lw + 2) / 2) := hLo
  have hoL' : nL g ≤ (outA x ar g).length := by rw [hoL]; show (listOut g.lw).length ≤ _; omega
  have hidx : (s.regs.r9.toBitVec - s.regs.r10.toBitVec) >>> 3 = BitVec.ofNat 64 (offA g (oA x ar)) := by
    rw [h9, h10, off_shr x ar g _ (by omega) (by omega)]
    simp only [offA]
  have hid := fun (_ : Unit) => (⟨hfx, hdi, h14, hk4, h9, hn, hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrsp8, hfit,
    hax, h10, hwT, h14x, harea, hsiD, hdesc, hroom, htop, hacc, hgok, hswD, hdl, hswL, hcntL, hind, hrec, hswA, hcA,
    hswC, hcC, hT, hol, hcap, hD, hLo, hRo, hoL, hnL, hoL', hidx⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear hfx hdi h14 hk4 h9 hn hsp hsaved hdf hkept hal hstk hsi hrsp8 hfit hax h10 hwT h14x harea hsiD hdesc hroom
    htop hacc hgok hswD hdl hswL hcntL hind hrec hswA hcA hswC hcC hT hol hcap hD hLo hRo hoL hnL hoL' hidx
  xrun hk
  all_goals (refine match hid () with
    | ⟨hfx, hdi, h14, hk4, h9, hn, hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrsp8, hfit, hax, h10, hwT, h14x, harea,
      hsiD, hdesc, hroom, htop, hacc, hgok, hswD, hdl, hswL, hcntL, hind, hrec, hswA, hcA, hswC, hcC, hT, hol, hcap,
      hD, hLo, hRo, hoL, hnL, hoL', hidx⟩ => ?_; clear hid)
  xcut .all
  · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrsp8⟩, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, hdi, h14, hk4, h9, rfl,
      ?_, by simp⟩
    have := ((halves g.aw).getD 0 0#32).isLt
    rw [BitVec.toNat_add, BitVec.toNat_setWidth]
    simp only [cntW, BitVec.toNat_ofNat]
    omega
  · rw [hidx, hdr_ind x ar g hk4] at hm
    simp only [frameM, areaM, BitVec.toNat_zero]
    rw [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
    xsep hm
  · simp only [mu, rank]; omega

/-! ### The REC arm's facts -/

theorem rx_c2 (x : CmE) : BitVec.setWidth 64 (BitVec.setWidth 32 (dwW x 1 >>> 32)) =
    BitVec.ofNat 64 ((dwW x 1).toNat / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [ConLecheX86.Prove.Env.InstallCv.zext32_toNat, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have := (dwW x 1).isLt
  omega

theorem rx_hdr (x : CmE) (ar : Bool) (g : CmG) (hk6 : kindB x = 6) (a : BitVec 64)
    (ha : a.toNat = offA g (oA x ar)) (hy : offA g (oA x ar) < 2 ^ 32) :
    (((hLps x ar g).set 2 (BitVec.setWidth 64 (BitVec.setWidth 32 (dwW x 1 >>> 32)))).set 5 0#64).set 4
      (a <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 (dwW x 5))) = hFin x ar g := by
  have h4 : ¬ kindB x = 4 := by omega
  have hT : hasTab x ar = false := by simp [hasTab, hk6]
  have h46 : kindB x = 4 ∨ kindB x = 6 := Or.inr hk6
  have e4 : (a <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 (dwW x 5))) = pack (nRul x) (offA g (oA x ar)) :=
    ConLecheX86.Prove.Env.InstallCv.or_shl_pack ha (ConLecheX86.Prove.Env.InstallCv.zext32_toNat _)
      (Nat.mod_lt _ (by decide)) hy
  rw [e4, rx_c2]
  simp only [hLps, hFin, hdrW, hdrOut, List.set_cons_succ, List.set_cons_zero, List.getD_cons_succ,
    List.getD_cons_zero, if_pos h46, if_neg h4, if_pos hk6, hT, Bool.false_eq_true, if_false]

theorem rx_off (x : CmE) (ar : Bool) (g : CmG) (t : MachineData) (hfx : Fx x ar g t) {r9 r10 : BitVec 64}
    (hft : oA x ar + szA x ar g ≤ (wsA x ar).length) (h10 : r10 = bA x ar)
    (h9 : r9 = topA x ar + 48#64 + BitVec.ofNat 64 (4 * nL g)) :
    ((r9 - r10) >>> 3).toNat = offA g (oA x ar) ∧ offA g (oA x ar) < 2 ^ 32 := by
  have hcap := wsA_cap x ar g t hfx
  have hsz := szA_ge x ar g
  have hLo := listOut_length g.lw hfx.2.2.1.2.2.2.1
  have hnl : nL g = 2 * ((cntW g.lw + 2) / 2) := hLo
  simp only [nL, oA, bA, topA, wsA, szA] at hft hcap hsz hnl h9 h10 ⊢
  have e : r9 - r10 = BitVec.ofNat 64 (8 * aTop x.e ar + 48 + 4 * (listOut g.lw).length) := by
    rw [h9, h10]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (aBase x.e ar).isLt
    omega
  simp only [offA]
  rw [e, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  constructor <;> omega

theorem rx_r8 (x : CmE) : (BitVec.setWidth 64 (BitVec.setWidth 32 (dwW x 5)) +
    BitVec.setWidth 64 (BitVec.setWidth 32 (dwW x 5))).toNat = 2 * nRul x := by
  rw [BitVec.toNat_add, ConLecheX86.Prove.Env.InstallCv.zext32_toNat]
  simp only [nRul]
  have := Nat.mod_lt (dwW x 5).toNat (show 0 < 2 ^ 32 by decide)
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- **The REC arm**: header words 2, 5, 4, `rdi = fire << 32`, the rule count, to
the cut `rules` (nRules > 0) or `rulese`. At its entry the lps list is written (`b = nL`), `r9` after it. -/
theorem rec_exit {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) {n : Nat} {s : MachineData} (hb : Base t s) (hfx : Fx x ar g t) (hft : Fit x ar g s)
    (h14 : s.regs.r14 = t.regs.r14) (hk6 : kindB x = 6)
    (h9 : s.regs.r9.toBitVec = topA x ar + 48#64 + BitVec.ofNat 64 (4 * nL g))
    (hn : 16 * ((outA x ar g).length + 1 - nL g) + 9 < n) :
    ExitS (fun a s' => Runs a s' ((cuts x ar g Rf ra t).Tgt (Out x ar Rf ra t) n))
      (Kraken.Labels.label! "ib_crec_make__rec") s (frameM Rf ra (areaM x ar g (hLps x ar g) (nL g) 0 s) s) := by
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrsp8⟩ := hb
  obtain ⟨hfit, hax, h10, hwH, hwT⟩ := hft
  obtain ⟨⟨h14x, harea, hsiD, hdesc, hroom, htop⟩, hacc, ⟨hswD, hdl, hswL, hcntL, hind, hrec⟩, hgok⟩ := id hfx
  have hD : s.regs.rsi.toBitVec = x.D := by rw [hsi]; exact hsiD
  have d12 : RdFrom x.src (s.regs.rsi.toBitVec + 12#64) .W32 (((dwW x 1) >>> 32).setWidth 32) := by
    rw [hD]; exact (hswD 1 (by omega)).2.2.1
  have d12' := d12.2
  have d32q : RdFrom x.src (s.regs.rsi.toBitVec + 32#64) .W64 (dwW x 4) := by
    rw [hD]; exact (hswD 4 (by omega)).1
  have d32q' := d32q.2
  have d40 : RdFrom x.src (s.regs.rsi.toBitVec + 40#64) .W32 ((dwW x 5).setWidth 32) := by
    rw [hD]; exact (hswD 5 (by omega)).2.1
  have d40' := d40.2
  have d48 : RdFrom x.src (s.regs.rsi.toBitVec + 48#64) .W64 (dwW x 6) := by
    rw [hD]; exact (hswD 6 (by omega)).1
  have d48' := d48.2
  have hL6 : (hLps x ar g).length = 6 := rfl
  simp only [frameM, areaM]
  have hof := rx_off x ar g t hfx hfit h10 h9
  have hhd := rx_hdr x ar g hk6 _ hof.1 hof.2
  have hid := fun (_ : Unit) => (⟨hfx, h14, hk6, h9, hn, hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrsp8, hfit, hax,
    h10, hwT, h14x, harea, hsiD, hdesc, hroom, htop, hacc, hgok, hswD, hdl, hswL, hcntL, hind, hrec, hD, hof, hhd⟩ :
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear hfx h14 hk6 h9 hn hsp hsaved hdf hkept hal hstk hsi hrsp8 hfit hax h10 hwT h14x harea hsiD hdesc hroom htop
    hacc hgok hswD hdl hswL hcntL hind hrec hD hof hhd
  xrun hk
  all_goals (refine match hid () with
    | ⟨hfx, h14, hk6, h9, hn, hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrsp8, hfit, hax, h10, hwT, h14x, harea,
      hsiD, hdesc, hroom, htop, hacc, hgok, hswD, hdl, hswL, hcntL, hind, hrec, hD, hof, hhd⟩ => ?_; clear hid)
  ·
    rename_i hnf _ _ hz
    have h0 : nRul x = 0 := by
      have := congrArg BitVec.toNat hz
      rw [rx_r8] at this; simp at this; omega
    xcut .rulese
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrsp8⟩, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, h9,
        by show (0#64).toNat = _; rw [h0]; rfl⟩
    · simp only [frameM, areaM]
      rw [hhd] at hm
      rw [h0, Nat.mul_zero, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · simp only [mu, rank, nF]; omega
  ·
    rename_i hnf _ _ hz
    have hpos : 0 < nRul x := by
      rcases Nat.eq_zero_or_pos (nRul x) with h | h
      · exfalso; rw [beq_eq_false_iff_ne] at hz; apply hz; apply BitVec.eq_of_toNat_eq; rw [rx_r8, h]; rfl
      · exact h
    xcut .rules
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrsp8⟩, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hpos, h9,
        rfl, rx_r8 x, trivial, by omega, ?_⟩
      show 0#64 = BitVec.ofNat 64 (fireOff x g (oA x ar)) <<< 32
      have hnh : hasFire x = false := by simp only [hasFire, hnf, bne_self_eq_false]
      rw [fireOff, hnh]
      simp
    · simp only [frameM, areaM]
      rw [hhd] at hm
      rw [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · simp only [mu, rank]; omega
  ·
    rename_i hf _ _ _ _ hz
    have hhf : hasFire x = true := by simp only [hasFire, bne, hf, Bool.not_false]
    have h0 : nRul x = 0 := by
      have := congrArg BitVec.toNat hz
      rw [rx_r8] at this; simp at this; omega
    xcut .rulese
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrsp8⟩, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, h9,
        by show (0#64).toNat = _; rw [h0]; rfl⟩
    · simp only [frameM, areaM]
      rw [hhd] at hm
      rw [h0, Nat.mul_zero, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · simp only [mu, rank, nF]; omega
  ·
    rename_i hf _ _ _ _ hz
    have hhf : hasFire x = true := by simp only [hasFire, bne, hf, Bool.not_false]
    have hpos : 0 < nRul x := by
      rcases Nat.eq_zero_or_pos (nRul x) with h | h
      · exfalso; rw [beq_eq_false_iff_ne] at hz; apply hz; apply BitVec.eq_of_toNat_eq; rw [rx_r8, h]; rfl
      · exact h
    xcut .rules
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrsp8⟩, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hpos, h9,
        rfl, rx_r8 x, trivial, by omega, ?_⟩
      show ((s.regs.r9.toBitVec - s.regs.r10.toBitVec) >>> 3 +
        BitVec.setWidth 64 (BitVec.setWidth 32 (dwW x 5)) * 2#64) <<< 32 = BitVec.ofNat 64 (fireOff x g (oA x ar)) <<< 32
      rw [fireOff, if_pos hhf]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hof.1,
        ConLecheX86.Prove.Env.InstallCv.zext32_toNat]
      simp only [nRul]
      have := hof.2
      omega
    · simp only [frameM, areaM]
      rw [hhd] at hm
      rw [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · simp only [mu, rank]; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem lpse_exit {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) {n : Nat} {s : MachineData} (hb : Base t s) (hfx : Fx x ar g t) (hft : Fit x ar g s)
    (hdi : s.regs.rdi = t.regs.rdi) (h14 : s.regs.r14 = t.regs.r14) (h9 : s.regs.r9.toBitVec = topA x ar + 48#64)
    (hrd : s.regs.rdx.toBitVec.toNat = nL g) (hn : 16 * ((outA x ar g).length + 1 - nL g) + 12 < n) :
    ExitS (fun a s' => Runs a s' ((cuts x ar g Rf ra t).Tgt (Out x ar Rf ra t) n))
      (Kraken.Labels.label! "ib_crec_make__lpse") s (frameM Rf ra (areaM x ar g (hLps x ar g) 0 (nL g) s) s) := by
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrsp8⟩ := hb
  obtain ⟨hfit, hax, h10, hwH, hwT⟩ := hft
  obtain ⟨⟨h14x, harea, hsiD, hdesc, hroom, htop⟩, hacc, ⟨hswD, hdl, hswL, hcntL, hind, hrec⟩, hgok⟩ := id hfx
  have hol := outA_len x ar g t hfx
  have hcap := wsA_cap x ar g t hfx
  have hLo := listOut_length g.lw hcntL
  obtain ⟨Ro, hRo⟩ := outA_lps x ar g
  have hoL : (outA x ar g).length = (listOut g.lw).length + Ro.length := by rw [hRo, List.length_append]
  have hnL : nL g = 2 * ((cntW g.lw + 2) / 2) := hLo
  have hoL' : nL g ≤ (outA x ar g).length := by rw [hoL]; show (listOut g.lw).length ≤ _; omega
  have hfr := frA_length x ar
  have hD : s.regs.rsi.toBitVec = x.D := by rw [hsi]; exact hsiD
  have d0 : RdFrom x.src s.regs.rsi.toBitVec .W8 ((dwW x 0).setWidth 8) := by
    have := (hswD 0 (by omega)).2.2.2
    rw [hD]; simpa using this
  have d0' := d0.2
  have d12 : RdFrom x.src (s.regs.rsi.toBitVec + 12#64) .W32 (((dwW x 1) >>> 32).setWidth 32) := by
    rw [hD]; exact (hswD 1 (by omega)).2.2.1
  have d12' := d12.2
  have d32 : RdFrom x.src (s.regs.rsi.toBitVec + 32#64) .W32 ((dwW x 4).setWidth 32) := by
    rw [hD]; exact (hswD 4 (by omega)).2.1
  have d32' := d32.2
  have d32q : RdFrom x.src (s.regs.rsi.toBitVec + 32#64) .W64 (dwW x 4) := by
    rw [hD]; exact (hswD 4 (by omega)).1
  have d32q' := d32q.2
  have d40 : RdFrom x.src (s.regs.rsi.toBitVec + 40#64) .W32 ((dwW x 5).setWidth 32) := by
    rw [hD]; exact (hswD 5 (by omega)).2.1
  have d40' := d40.2
  have d48 : RdFrom x.src (s.regs.rsi.toBitVec + 48#64) .W64 (dwW x 6) := by
    rw [hD]; exact (hswD 6 (by omega)).1
  have d48' := d48.2
  have hL6 : (hLps x ar g).length = 6 := rfl
  simp only [frameM, areaM]
  rw [lps_split x ar g _ _ hoL', List.take_zero, X86WP.Heap.pointsToWords32_nil, SepProp.emp_sepConj]
  have hr9e : s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 = s.regs.r9.toBitVec + BitVec.ofNat 64 (4 * nL g) := by
    rw [mul4_ofNat, hrd]
  have h9r : s.regs.rax.toBitVec + 48#64 = s.regs.r9.toBitVec := by rw [h9, hax]
  have hid := fun (_ : Unit) => (⟨hfx, hdi, h14, h9, hrd, hn, hsp, hsaved, hdf, hkept, hal, hstk, hsi, hfit, hax,
    h10, hwT, h14x, harea, hsiD, hdesc, hroom, htop, hacc, hgok, hswD, hdl, hswL, hcntL, hind, hrec, hol, hcap, hLo,
    hRo, hoL, hnL, hoL', hfr, hD, d32q, d32q', d40, d40', d48, d48', hr9e, h9r⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear hfx hdi h14 h9 hrd hn hsp hsaved hdf hkept hal hstk hsi hfit hax h10 hwT h14x harea hsiD hdesc hroom htop
    hacc hgok hswD hdl hswL hcntL hind hrec hol hcap hLo hRo hoL hnL hoL' hfr hD d32q d32q' d40 d40' d48 d48' hr9e
    h9r
  xrun hk stops ["ib_crec_make__ind", "ib_crec_make__rec"]
  all_goals (refine match hid () with
    | ⟨hfx, hdi, h14, h9, hrd, hn, hsp, hsaved, hdf, hkept, hal, hstk, hsi, hfit, hax, h10, hwT, h14x, harea, hsiD,
      hdesc, hroom, htop, hacc, hgok, hswD, hdl, hswL, hcntL, hind, hrec, hol, hcap, hLo, hRo, hoL, hnL, hoL', hfr,
      hD, d32q, d32q', d40, d40', d48, d48', hr9e, h9r⟩ => ?_; clear hid)
  ·
    have hk4 := kind_eq (c := 4) (by omega) (by assumption)
    intro m hm
    refine ind_exit hk x ar g Rf ra t ?_ hfx ?_ ?_ ?_ hk4 ?_ (by omega) m ?_
    · exact ⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrsp8⟩
    · exact ⟨hfit, hax, h10, hwH, hwT⟩
    · exact hdi
    · exact h14
    · show s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 = _
      rw [hr9e, h9]
    · simp only [frameM, areaM]
      rw [hr9e, h9r, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
  ·
    have hk4 := kind_ne (c := 4) (by omega) (by assumption)
    have hk6 := kind_eq (c := 6) (by omega) (by assumption)
    intro m hm
    refine rec_exit hk x ar g Rf ra t ?_ hfx ?_ ?_ hk6 ?_ (by omega) m ?_
    · exact ⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrsp8⟩
    · exact ⟨hfit, hax, h10, hwH, hwT⟩
    · exact h14
    · show s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 = _
      rw [hr9e, h9]
    · simp only [frameM, areaM]
      rw [hr9e, h9r, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
  ·
    xend
    have hk4 := kind_ne (c := 4) (by omega) (by assumption)
    have hk6 := kind_ne (c := 6) (by omega) (by assumption)
    have hoC := outA_ctor x ar g hk4 hk6
    rw [hdr_ctor x ar g hk4 hk6] at hm
    refine ret_out (b := nL g) (j := 0) hfx hfit (by rw [hoC]; rfl) ?_ hdf hsaved hkept hax ?_ hsi ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp]
    · show s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 = _
      rw [hr9e, h9]
    · show m ⊨ _
      simp only [areaM]
      rw [hr9e, ← hsp, h9r]
      xsep hm

end RLps

variable [XHost]

namespace RAll
open RRec (getD_app_l getD_app_r getD_take getD_drop)

theorem listOut_len (ws : List (BitVec 64)) (h : cntW ws + 1 ≤ 2 * ws.length) :
    (listOut ws).length = cntW ws + 1 + (if cntW ws % 2 = 0 then 1 else 0) := RRec.listOut_len ws h

theorem listOut_getD (ws : List (BitVec 64)) (h : cntW ws + 1 ≤ 2 * ws.length) (j : Nat) (hj : j ≤ cntW ws) :
    (listOut ws).getD j 0#32 = (halves ws).getD j 0#32 := by
  unfold listOut
  rw [getD_app_l _ _ _ _ (by simp only [List.length_take, ConLecheX86.Prove.Env.Halves.length_halves]; omega),
    getD_take _ _ _ _ (by omega)]

theorem listOut_pad (ws : List (BitVec 64)) (h : cntW ws + 1 ≤ 2 * ws.length) (he : cntW ws % 2 = 0) :
    (listOut ws).getD (cntW ws + 1) 0#32 = 0#32 := by
  unfold listOut
  have hl : ((halves ws).take (cntW ws + 1)).length = cntW ws + 1 := by
    simp only [List.length_take, ConLecheX86.Prove.Env.Halves.length_halves]; omega
  rw [if_pos he, getD_app_r _ _ _ _ (by omega), hl, Nat.sub_self]
  rfl

theorem outA_ind (x : CmE) (ar : Bool) (g : CmG) (h4 : kindB x = 4) :
    outA x ar g = listOut g.lw ++ listOut g.aw ++ listOut g.cw ++ (if hasTab x ar then tabOut g else []) := by
  simp only [outA, tailOut, if_pos h4]

theorem outA_nL (x : CmE) (ar : Bool) (g : CmG) (h4 : kindB x = 4) (i : Nat) (hi : i < (listOut g.aw).length) :
    (outA x ar g).getD (nL g + i) 0#32 = (listOut g.aw).getD i 0#32 := by
  rw [outA_ind x ar g h4, List.append_assoc, List.append_assoc, getD_app_r _ _ _ _ (by simp only [nL]; omega),
    show nL g + i - (listOut g.lw).length = i by simp only [nL]; omega,
    getD_app_l _ _ _ _ hi]

theorem outA_len_ge (x : CmE) (ar : Bool) (g : CmG) (h4 : kindB x = 4) :
    nLA g + (listOut g.cw).length ≤ (outA x ar g).length := by
  rw [outA_ind x ar g h4]; simp only [List.length_append, nLA, nL]; omega

theorem off_val (r9 r10 K : BitVec 64) (o L n : Nat)
    (h9 : r9 = r10 + BitVec.ofNat 64 (8 * o) + 48#64 + BitVec.ofNat 64 (4 * L)) (hK : K.toNat = n)
    (hL : L % 2 = 0) (hn : n % 2 = 0) (hb : o + 6 + (L + n) / 2 < 2 ^ 32) :
    (BitVec.setWidth 32 ((r9 + K * 4#64 - r10) >>> 3)).toNat = o + 6 + L / 2 + n / 2 := by
  subst h9
  have e : r10 + BitVec.ofNat 64 (8 * o) + 48#64 + BitVec.ofNat 64 (4 * L) + K * 4#64 - r10 =
      BitVec.ofNat 64 (8 * o + 48 + 4 * L + 4 * n) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, hK]
    omega
  rw [e, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

theorem pack_putW (old : BitVec 32) (a c : Nat) (v : BitVec 32) (ha : a < 2 ^ 32) (hv : v.toNat = c) :
    putW (old ++ BitVec.ofNat 32 a) 4 .W32 v = ConLecheX86.Prove.Store.pack a c := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_putW _ 4 .W32 v (by decide), ConLecheX86.Prove.Env.Halves.append_toNat]
  have hc : c < 2 ^ 32 := hv ▸ v.isLt
  have hold := old.isLt
  simp only [ConLecheX86.Prove.Store.pack, BitVec.toNat_ofNat, Width.bytes, hv]
  omega

theorem hdr4_ct [XHost] (x : CmE) (ar : Bool) (g : CmG) (h4 : kindB x = 4) (v : BitVec 32)
    (hv : v.toNat = offC g (oA x ar)) (hA : offA g (oA x ar) < 2 ^ 32) :
    (hAll x ar g).set 4 (putW ((hAll x ar g).getD 4 0#64) 4 .W32 v) = hCt x ar g := by
  have e : (hAll x ar g).getD 4 0#64 =
      (oldW x ar 4).extractLsb' 32 32 ++ BitVec.ofNat 32 (offA g (oA x ar)) := rfl
  have e2 : hdrW x ar g 4 = pack (offA g (oA x ar)) (offC g (oA x ar)) := by
    simp only [hdrW, hdrOut, List.getD_cons_succ, List.getD_cons_zero, h4, if_true]
  rw [e, pack_putW _ _ _ v hA hv, ← e2]
  rfl

theorem rest_split [XHost] (x : CmE) (ar : Bool) (g : CmG) (r : BitVec 64) (b j : Nat)
    (hbj : b + j ≤ (outA x ar g).length) :
    (r ↦₃₂* restA x ar g b j) = (r ↦₃₂* ((outA x ar g).drop b).take j) ∗
      ((r + BitVec.ofNat 64 (4 * j)) ↦₃₂* restA x ar g (b + j) 0) := by
  have hl2 : (((outA x ar g).drop b).take j).length = j := by
    simp only [List.length_take, List.length_drop]; omega
  have hR : restA x ar g (b + j) 0 = (frA x ar).drop (b + j) := by simp [restA]
  rw [hR]; unfold restA; rw [WordList.words32_append, hl2]

theorem take_split [XHost] (x : CmE) (ar : Bool) (g : CmG) (a : BitVec 64) (b j : Nat)
    (hbj : b + j ≤ (outA x ar g).length) :
    (a ↦₃₂* (outA x ar g).take (b + j)) = (a ↦₃₂* (outA x ar g).take b) ∗
      ((a + BitVec.ofNat 64 (4 * b)) ↦₃₂* ((outA x ar g).drop b).take j) := by
  have hl1 : ((outA x ar g).take b).length = b := by simp only [List.length_take]; omega
  rw [List.take_add, WordList.words32_append, hl1]

end RAll

open RLps in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The region of the cut `lps`. -/
theorem r_lps {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x ar g Rf ra t).Region (Out x ar Rf ra t) .lps := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrsp8⟩, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, hdi, h14, h9, hcx,
    h8, hdx⟩ := hpre
  obtain ⟨⟨h14x, harea, hsiD, hdesc, hroom, htop⟩, hacc, ⟨hswD, hdl, hswL, hcntL, hind, hrec⟩, hgok⟩ := id hfx
  have r1 : RdFrom x.src (s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64) .W32
      ((halves g.lw).getD s.regs.rdx.toBitVec.toNat 0#32) := by
    rw [hcx, mul4_ofNat]; exact srcWords_u32 hswL (by omega)
  have r1' := r1.2
  obtain ⟨Ro, hRo⟩ := outA_lps x ar g
  have hLo := listOut_length g.lw hcntL
  have hoL : (outA x ar g).length = 2 * ((cntW g.lw + 2) / 2) + Ro.length := by rw [hRo, List.length_append, hLo]
  have hfr := frA_length x ar
  have hsz := szA_ge x ar g
  have hlen : s.regs.rdx.toBitVec.toNat < (restA x ar g 0 s.regs.rdx.toBitVec.toNat).length := by
    rw [restA_length x ar g 0 _ (by omega) (by omega)]; omega
  have hwR : WrOK s.regs.r9.toBitVec (4 * (frA x ar).length) := by rw [h9, ← hax]; exact hwT
  have hw1 : WrOK (s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64) 4 := by
    rw [mul4_ofNat]; exact hwR.sub _ _ (by omega)
  have hv1 := listOut_getD g.lw hcntL _ hdx
  rw [← outA_getD x ar g _ (by omega)] at hv1
  have hL6 : (hLps x ar g).length = 6 := rfl
  simp only [frameM, areaM]
  have hol := outA_len x ar g t hfx
  have hnL : nL g = 2 * ((cntW g.lw + 2) / 2) := hLo
  xrun hk stops ["ib_crec_make__lpse"]
  ·
    have ⟨hd1, hd2⟩ := ConLecheX86.Prove.Env.InstallCv.rdx_next (a := s.regs.rdx.toBitVec) (b := s.regs.r8.toBitVec)
      (by assumption) h8 (by omega)
    rw [← hv1, restA_set0 x ar g _ (by omega) (by omega)]
    xcut .lps
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrsp8⟩, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, hdi, h14, h9, hcx,
        h8, by rw [hd1]; omega⟩
    · simp only [frameM, areaM]
      rw [hd1, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · simp only [mu, rank]; rw [hd1]; omega
  ·
    have hlast := ConLecheX86.Prove.Env.InstallCv.rdx_last (by assumption) h8 (by omega)
    have hevn := ConLecheX86.Prove.Env.InstallCv.bit_even (by assumption)
    have hr1 : (s.regs.rdx.toBitVec + 1#64).toNat = s.regs.rdx.toBitVec.toNat + 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hodd : cntW g.lw % 2 = 1 := by omega
    have hnl : nL g = s.regs.rdx.toBitVec.toNat + 1 := by omega
    intro m hm
    rw [← hv1, restA_set0 x ar g _ (by omega) (by omega)] at hm
    refine lpse_exit hk x ar g Rf ra t ?_ hfx ?_ ?_ ?_ ?_ ?_ ?_ m ?_
    · exact ⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrsp8⟩
    · exact ⟨hfit, hax, h10, hwH, hwT⟩
    · exact hdi
    · exact h14
    · exact h9
    · show (s.regs.rdx.toBitVec + 1#64).toNat = _
      rw [hr1, hnl]
    · simp only [mu, rank]; omega
    · simp only [frameM, areaM]
      rw [hnl, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
  ·
    have hlast := ConLecheX86.Prove.Env.InstallCv.rdx_last (by assumption) h8 (by omega)
    have hodd := ConLecheX86.Prove.Env.InstallCv.bit_odd (by assumption)
    have hr1 : (s.regs.rdx.toBitVec + 1#64).toNat = s.regs.rdx.toBitVec.toNat + 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hev : cntW g.lw % 2 = 0 := by omega
    have hnl : nL g = s.regs.rdx.toBitVec.toNat + 2 := by omega
    have hr2 : (s.regs.rdx.toBitVec + 2#64).toNat = s.regs.rdx.toBitVec.toNat + 2 := by
      have := cntW_lt g.lw
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hp0 : (outA x ar g).getD (s.regs.rdx.toBitVec.toNat + 1) 0#32 = 0#32 := by
      rw [outA_getD x ar g _ (by omega), hlast]; exact listOut_pad g.lw hcntL hev
    rw [← hv1, restA_set0 x ar g _ (by omega) (by omega)]
    have hlen2 : (s.regs.rdx.toBitVec + 1#64).toNat <
        (restA x ar g 0 (s.regs.rdx.toBitVec.toNat + 1)).length := by
      rw [restA_length x ar g 0 _ (by omega) (by omega), hr1]; omega
    have hw2 : WrOK (s.regs.r9.toBitVec + (s.regs.rdx.toBitVec + 1#64) * 4#64) 4 := by
      rw [mul4_ofNat]; exact hwR.sub _ _ (by omega)
    xrun hk stops ["ib_crec_make__lpse"]
    intro m hm
    rw [hr1, restA_setv x ar g _ _ hp0 (by omega) (by omega)] at hm
    refine lpse_exit hk x ar g Rf ra t ?_ hfx ?_ ?_ ?_ ?_ ?_ ?_ m ?_
    · exact ⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrsp8⟩
    · exact ⟨hfit, hax, h10, hwH, hwT⟩
    · exact hdi
    · exact h14
    · exact h9
    · show (s.regs.rdx.toBitVec + 2#64).toNat = _
      rw [hr2, hnl]
    · simp only [mu, rank]; omega
    · simp only [frameM, areaM]
      rw [hnl, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm

open ConLecheX86.Prove.Env.InstallCv (rdx_next rdx_last bit_odd bit_even) in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The region of the cut `all`. -/
theorem r_all {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x ar g Rf ra t).Region (Out x ar Rf ra t) .all := by
  xenter hk
  obtain ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, hdi, h14, hk4, hr9, hcx, hr8, hdx⟩ := hpre
  have hsrc := hfx.2.2.1
  have hi := hsrc.2.2.2.2.1 hk4
  have hO : (outA x ar g).length = 2 * (szA x ar g - 6) :=
    tailOut_length' x ar g (oA x ar) ⟨hsrc.2.2.2.1, fun _ => ⟨hi.2.1, hi.2.2.2.1, fun hT => (hi.2.2.2.2 hT).2⟩,
      fun h6 => absurd h6 (by omega)⟩
  have hOF := RRec.outA_le x ar g hO hfit
  have hLa := RAll.listOut_len g.aw hi.2.1
  have hLc := RAll.listOut_len g.cw hi.2.2.2.1
  have hOge := RAll.outA_len_ge x ar g hk4
  simp only [nLA] at hOge
  have hLa' : cntW g.aw + 1 ≤ (listOut g.aw).length := by rw [hLa]; omega
  simp only [frameM, areaM] at hmem ⊢
  have h1 : RdFrom x.src (s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64) .W32
      ((halves g.aw).getD s.regs.rdx.toBitVec.toNat 0#32) := by
    have := srcWords_u32 hi.1 (j := s.regs.rdx.toBitVec.toNat) (by omega)
    rwa [show s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64 =
      dwW x 4 + BitVec.ofNat 64 (4 * s.regs.rdx.toBitVec.toNat) by
        rw [hcx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega]
  have h1' := h1.2
  have hv : (outA x ar g).getD (nL g + s.regs.rdx.toBitVec.toNat) 0#32 =
      (halves g.aw).getD s.regs.rdx.toBitVec.toNat 0#32 := by
    rw [RAll.outA_nL _ _ _ hk4 s.regs.rdx.toBitVec.toNat (by omega), RAll.listOut_getD g.aw hi.2.1 _ hdx]
  have hset := RRec.restA_set x ar g (nL g) s.regs.rdx.toBitVec.toNat _ (by omega) hOF hv
  have hlen := RRec.restA_len x ar g (nL g) s.regs.rdx.toBitVec.toNat (by omega) hOF
  have hw9 : WrOK s.regs.r9.toBitVec (4 * ((frA x ar).length - nL g)) := by
    have := hwT.sub (4 * nL g) (4 * ((frA x ar).length - nL g)) (by omega)
    rwa [hax, ← hr9] at this
  have hr8' : s.regs.r8.toBitVec.toNat = cntW g.aw + 1 := hr8
  have hdx' : s.regs.rdx.toBitVec.toNat < cntW g.aw + 1 := by omega
  have hlA : (hAll x ar g).length = 6 := rfl
  have hD : t.regs.rsi.toBitVec = x.D := hfx.1.2.2.1
  have h2 : RdFrom x.src (s.regs.rsi.toBitVec + 40#64) .W64 (dwW x 5) := by
    have := (hsrc.1 5 (by rw [hsrc.2.1]; omega)).1
    rwa [hb.2.2.2.2.2.2.1, hD]
  have h2' := h2.2
  have h3 : RdFrom x.src (dwW x 5) .W32 ((halves g.cw).getD 0 0#32) := by
    have := srcWords_u32 hi.2.2.1 (j := 0) (by omega)
    rwa [show dwW x 5 + BitVec.ofNat 64 (4 * 0) = dwW x 5 by simp] at this
  have h3' := h3.2
  have hcap : (wsA x ar).length < 2 ^ 32 := by
    have hroom := hfx.1.2.2.2.2.1
    cases ar
    · have := hroom.2.1; simp only [wsA, aWords, cOvlRecW] at this ⊢; omega
    · exact hroom.2.1
  have hLl := RAll.listOut_len g.lw hsrc.2.2.2.1
  have hnL : nL g % 2 = 0 := by simp only [nL]; split at hLl <;> omega
  have hA : offA g (oA x ar) < 2 ^ 32 := by simp only [offA]; simp only [nL] at hOge; omega
  have h9 : s.regs.r9.toBitVec = s.regs.r10.toBitVec + BitVec.ofNat 64 (8 * oA x ar) + 48#64 +
      BitVec.ofNat 64 (4 * nL g) := by rw [hr9, h10]
  xrun hk
  ·
    have ⟨hd1, hd2⟩ := rdx_next (by assumption) hr8' hdx'
    xcut .all
    · exact ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, hdi, h14, hk4, hr9, hcx, hr8, by rw [hd1]; omega⟩
    · rw [hset] at hm
      simp only [frameM, areaM]
      rw [hd1, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · simp only [mu, rank]; rw [hd1]; omega
  ·
    rename_i hl _ hevb _ _ _
    have hl1 := rdx_last hl hr8' hdx'
    have he := bit_even hevb
    have hp1 : (s.regs.rdx.toBitVec + 1#64).toNat = cntW g.aw + 1 := by rw [hl, hr8']
    have hodd : cntW g.aw % 2 = 1 := by omega
    have hLaV : (listOut g.aw).length = cntW g.aw + 1 := by rw [hLa, if_neg (by omega)]
    have hvC : (BitVec.setWidth 32 ((s.regs.r9.toBitVec + (s.regs.rdx.toBitVec + 1#64) * 4#64 -
        s.regs.r10.toBitVec) >>> 3)).toNat = offC g (oA x ar) := by
      rw [RAll.off_val _ _ _ _ _ _ h9 hp1 hnL (by omega) (by simp only [nL] at hOge ⊢; omega)]
      simp only [offC, offA, nL] at hLaV ⊢; omega
    xcut .ctors
    · refine ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, hdi, h14, hk4, ?_, rfl, ?_, Nat.zero_le _⟩
      · show s.regs.r9.toBitVec + (s.regs.rdx.toBitVec + 1#64) * 4#64 =
          topA x ar + 48#64 + BitVec.ofNat 64 (4 * nLA g)
        rw [hr9, WordList.ix4_addr0, hp1, BitVec.add_assoc (topA x ar + 48#64), BitVec.ofNat_add_ofNat]
        congr 2; simp only [nLA]; omega
      · show (BitVec.setWidth 64 ((halves g.cw).getD 0 0#32) + 1#64).toNat = cntW g.cw + 1
        have := ((halves g.cw).getD 0 0#32).isLt
        rw [BitVec.toNat_add, BitVec.toNat_setWidth]; simp only [cntW, BitVec.toNat_ofNat]; omega
    · have hr9a : s.regs.r9.toBitVec = s.regs.rax.toBitVec + 48#64 + BitVec.ofNat 64 (4 * nL g) := by
        rw [hr9, hax]
      rw [hset, RAll.hdr4_ct x ar g hk4 _ hvC hA, hl1,
        RAll.rest_split x ar g _ (nL g) (cntW g.aw + 1) (by omega), hr9a] at hm
      simp only [frameM, areaM]
      rw [show nLA g = nL g + (cntW g.aw + 1) by simp only [nLA]; omega,
        RAll.take_split x ar g _ (nL g) _ (by omega), WordList.ix4_addr0, hp1, hr9a,
        BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · simp only [mu, rank, nLA]; omega
  ·
    rename_i hl _ hoddb _ _ _
    have hl1 := rdx_last hl hr8' hdx'
    have ho := bit_odd hoddb
    have hp1 : (s.regs.rdx.toBitVec + 1#64).toNat = cntW g.aw + 1 := by rw [hl, hr8']
    have hev : cntW g.aw % 2 = 0 := by omega
    have hp2 : (s.regs.rdx.toBitVec + 2#64).toNat = cntW g.aw + 2 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hLaV : (listOut g.aw).length = cntW g.aw + 2 := by rw [hLa, if_pos hev]
    have hv2 : (outA x ar g).getD (nL g + (cntW g.aw + 1)) 0#32 = 0#32 := by
      rw [RAll.outA_nL _ _ _ hk4 _ (by omega), RAll.listOut_pad g.aw hi.2.1 hev]
    have hset2 := RRec.restA_set x ar g (nL g) (cntW g.aw + 1) _ (by omega) hOF hv2
    have hvC : (BitVec.setWidth 32 ((s.regs.r9.toBitVec + (s.regs.rdx.toBitVec + 2#64) * 4#64 -
        s.regs.r10.toBitVec) >>> 3)).toNat = offC g (oA x ar) := by
      rw [RAll.off_val _ _ _ _ _ _ h9 hp2 hnL (by omega) (by simp only [nL] at hOge ⊢; omega)]
      simp only [offC, offA, nL] at hLaV ⊢; omega
    xcut .ctors
    · refine ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, hdi, h14, hk4, ?_, rfl, ?_, Nat.zero_le _⟩
      · show s.regs.r9.toBitVec + (s.regs.rdx.toBitVec + 2#64) * 4#64 =
          topA x ar + 48#64 + BitVec.ofNat 64 (4 * nLA g)
        rw [hr9, WordList.ix4_addr0, hp2, BitVec.add_assoc (topA x ar + 48#64), BitVec.ofNat_add_ofNat]
        congr 2; simp only [nLA]; omega
      · show (BitVec.setWidth 64 ((halves g.cw).getD 0 0#32) + 1#64).toNat = cntW g.cw + 1
        have := ((halves g.cw).getD 0 0#32).isLt
        rw [BitVec.toNat_add, BitVec.toNat_setWidth]; simp only [cntW, BitVec.toNat_ofNat]; omega
    · have hr9a : s.regs.r9.toBitVec = s.regs.rax.toBitVec + 48#64 + BitVec.ofNat 64 (4 * nL g) := by
        rw [hr9, hax]
      rw [hset, hp1, hl1, hset2, RAll.hdr4_ct x ar g hk4 _ hvC hA,
        RAll.rest_split x ar g _ (nL g) (cntW g.aw + 2) (by omega), hr9a] at hm
      simp only [frameM, areaM]
      rw [show nLA g = nL g + (cntW g.aw + 2) by simp only [nLA]; omega,
        RAll.take_split x ar g _ (nL g) _ (by omega), WordList.ix4_addr0, hp2, hr9a,
        BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · simp only [mu, rank, nLA]; omega

end ConLecheX86.Prove.F11.Blk.CrecAny
