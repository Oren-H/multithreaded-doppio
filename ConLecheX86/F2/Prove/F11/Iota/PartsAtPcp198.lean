import ConLecheX86.F2.Prove.F11.Iota.PartsAtEnvU32198
import ConLecheX86.F2.Prove.F11.Iota.PartsAtLemmas
import ConLecheX86.Prove.Env.Halves
import ConLecheX86.Prove.F9.Halves
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFormerTy
import ConLecheX86.F2.Prove.F11.G4T.Common
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCode
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCuts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.Iota.PartsAtModel
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevels
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PA

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf (LiveLs u32s)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)
open ConLecheX86.F2.Prove.F11.Iota.IotaPartsAtB (code)
open ConLecheX86.Prove.Env.Halves (halves words_halves length_halves)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc)
open ConLecheX86.F2.Prove.Env (EnvRep)

/-- A read fact handed to the stepper before the step that needs it. -/
theorem wpS_have_rd198 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {addr : BitVec 64} {w : Width} {v : BitVec w.bits}
    (hrd : MemRd (SepProp.Satisfies P) addr w v)
    (h : MemRd (SepProp.Satisfies P) addr w v → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies P) := h hrd

theorem halves_eq (ws : List (BitVec 64)) : halves ws = ConLecheX86.Prove.F9.Pin.halves ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [halves, ConLecheX86.Prove.F9.Pin.halves_cons, ih]

theorem words32_eq (a : BitVec 64) (vs : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a vs = ConLecheX86.Prove.Store.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_cons, ih]

/-- **Cell `2o + j` of the halves is `u32At ws o j`**. -/
theorem halves_getD (ws : List (BitVec 64)) (o j : Nat) :
    ((halves ws).getD (2 * o + j) 0#32).toNat = ConLecheX86.Prove.Env.u32At ws o j := by
  rw [halves_eq]; exact ConLecheX86.Prove.F9.Pin.halves_getD ws o j

variable [XHost] (T : TierI) (L : EnvLink T.V)

/-- The frame's `+64` slot weakened (the only difference between `FrameB` at a cut and `FrameA`). -/
theorem frameB_s64 (a : IArgs T PA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T)
    {S64 S64' S56 : SepProp} (h : S64 ⊢ S64') :
    FrameB T a R ra t s g S64 S56 ⊢ FrameB T a R ra t s g S64' S56 := by
  delta FrameB
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left h)))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- **`ib_iota_parts_at__pcp`.** -/
theorem r_pcp {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 112 ≤ nd)
    (a : IArgs T PA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T)
    (lvls : Handle) (pins : List Handle) (i : Nat) (A : BitVec 64) :
    (cuts T L nd a R ra t).Region ((iotaPartsAtLL T L nd).Outcome 0 a R ra t) (.pcp g lvls pins i A) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, henv,
    hka, hext, hφ, hext_pk, hq1, hq2, hroom, hwl, hcnP, hmI, hrP, hnF⟩, hnest, hu32, hrbp, hile, hlen32, hrt, hw4, hw5,
    hw6, hcont, hlv, hlive⟩ := hpre
  obtain ⟨lv, hfire⟩ := hnest
  obtain ⟨⟨-, -, -, -, hφt, hlim, hneed, -⟩, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hparams : ∀ s : RState, @iotaParamsAtF2 RState T.I a.a.rl (aRP T a) (aCnP T a) s = .ok (pins, s) :=
    fun s => params_nested T hfire (aRP T a) (aCnP T a) s
  have hhead : headRun T a.a.cij.cv (aCnP T a) (aRP T a) a.a.rl a.σ = .ok ((lvls, pins), g.σ) :=
    headRun_ok T hcont (hparams g.σ)
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs104 : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 104#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by omega)
  rw [hts] at hsr hsw
  have hrl : a.rt.toNat + 72 ≤ a.rl.toNat := by have := hroom.le2; omega
  have hr48 := rec_rd hra hrbx hrl 48 (by omega)
  have hr40 := rec_rd hra hrbx hrl 40 (by omega)
  have hrbp' : s.regs.rbp.toBitVec = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq; rw [hrbp, BitVec.toNat_ofNat]; omega
  have hlenle : (pins.take i).length = i := by rw [List.length_take]; omega
  have hr8 : round8 (4 * pins.length) ≥ 4 * pins.length := by unfold round8; omega
  have hgrt := g.rt.isLt
  delta FrameB RoomU LPart
  rw [words9 hrbx.symm hwl, RecC, hw5, hw6]
  xrun hk
  ·
    rename_i hc
    have hge : ¬ i < pins.length := by
      rw [hrbp'] at hc
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hc
      omega
    have hieq : i = pins.length := by omega
    xcut (.pd g lvls pins)
    · exact ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo,
        henv, hka, hext, hφ, hext_pk, hq1, hq2, hroom, hwl, hcnP, hmI, hrP, hnF⟩, hw4, hw6, hw5, hhead, hlv, hlive⟩
    · have hm' := Satisfies.mono (sepConj_mono_right
        (frameB_s64 T a R ra t s g (pointsTo64_memRegion _ _))) hm
      rw [hieq, List.take_length] at hm'
      simp only [FrameB] at hm'
      delta FrameA FrameB RoomU ParL LChunk
      rw [words9 hrbx.symm hwl, RecC, hw5, hw6]
      simp only [sepConj_assoc, sepConj_pure_left_comm]
      refine sat_pure_intro hrt ?_
      xsep hm'
    · show 3 < 4 + (pins.length - i)
      omega
  ·
    rename_i hc
    have hlt : i < pins.length := by
      rw [hrbp'] at hc
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hc
      omega
    have hER : EnvRep g.σ.store a.fe g.x.img (L.img a.x.env) := by
      rw [← henv]; exact L.ok _ _ _ _ hrep.2.2.1
    have hEA : EnvAcc (L.img a.x.env) := by rw [← henv]; exact L.acc _ _ _ hka.2.2.1
    obtain ⟨b, ws, lim, q, Gr, hAe, hq, hlim', hval, hnw, hrd, hsplit⟩ :=
      env_u32 (S := a.S) hER hEA hu32
    obtain ⟨Q, hK⟩ := kcellsSplit T L a.S a.B g.x (by rw [henv]; exact hsplit)
    have hqi : q + i < 2 * ws.length := by omega
    have hA : A.toNat = b.toNat + 4 * q := by
      rw [hAe, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hi32 : i < 2 ^ 32 := by omega
    have hkrd : (A + s.regs.rbp.toBitVec * 4#64 - b).toNat = 4 * (q + i) := by
      rw [hAe, hrbp', show b + BitVec.ofNat 64 (4 * q) + BitVec.ofNat 64 i * 4#64 - b
          = BitVec.ofNat 64 (4 * q) + BitVec.ofNat 64 i * 4#64 by bv_omega,
        BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (4#64 : BitVec 64).toNat = 4 from rfl]
      omega
    have e4 : (g.q + s.regs.rbp.toBitVec * 4#64).toNat = g.q.toNat + 4 * i := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, hrbp, show (4#64 : BitVec 64).toNat = 4 from rfl]
      omega
    have haddr : g.q + BitVec.ofNat 64 (4 * i) = g.q + s.regs.rbp.toBitVec * 4#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [e4, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hsz : round8 (4 * pins.length) - 4 * i = 4 + (round8 (4 * pins.length) - 4 * i - 4) := by omega
    have hwr : WrOK (g.q + s.regs.rbp.toBitVec * 4#64) 4 :=
      room_wr hra (by rw [e4]; omega) (by rw [e4]; have := hroom.le2; omega)
    have hpi32 : pins[i] < 2 ^ 32 := by
      have h := hval i hlt; rw [← h]; exact Nat.mod_lt _ (by decide)
    have hcell : (halves ws).getD (q + i) 0#32 = BitVec.ofNat 32 pins[i] := by
      have e := halves_getD ws 0 (q + i)
      simp only [Nat.mul_zero, Nat.zero_add] at e
      apply BitVec.eq_of_toNat_eq
      rw [e, hval i hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpi32]
    rw [hlenle, hK, ← hS, ← hB, words_halves b ws, words32_eq b (halves ws), haddr, hsz,
      memRegion_split _ 4 _ (by omega)]
    refine wpS_have_rd198 (ConLecheX86.Prove.Store.MemRd.of_words32_in (a := b) (vs := halves ws)
      (off := 4 * (q + i)) (by xent) hkrd (by omega) (by rw [length_halves]; omega)) fun hmrd => ?_
    rw [show 4 * (q + i) / 4 = q + i by omega, hcell] at hmrd
    xrun hk
    xcut (.pcp g lvls pins (i + 1) A)
    · refine ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
        ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, henv, hka, hext, hφ, hext_pk, hq1, hq2, hroom, hwl, hcnP, hmI, hrP,
        hnF⟩, ⟨lv, hfire⟩, hu32, ?_, by omega, hlen32, hrt, hw4, hw5, hw6, hcont, hlv, hlive⟩
      show (s.regs.rbp.toBitVec + 1#64).toNat = i + 1
      rw [BitVec.toNat_add, hrbp, show (1#64 : BitVec 64).toNat = 1 from rfl]
      omega
    · have htake : pins.take (i + 1) = pins.take i ++ [pins[i]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
      have hu32s : u32s (pins.take (i + 1)) = u32s (pins.take i) ++ [BitVec.ofNat 32 pins[i]] := by
        rw [htake]; simp only [u32s, List.map_append, List.map_cons, List.map_nil]
      have hlen1 : (pins.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
      have hlenu : (u32s (pins.take i)).length = i := by
        simp only [u32s, List.length_map, List.length_take]; omega
      have haddr2 : g.q + BitVec.ofNat 64 (4 * (i + 1)) = g.q + s.regs.rbp.toBitVec * 4#64 + 4#64 := by
        have e5 : (g.q + s.regs.rbp.toBitVec * 4#64 + 4#64).toNat = g.q.toNat + 4 * i + 4 := by
          rw [BitVec.toNat_add, e4, show (4#64 : BitVec 64).toNat = 4 from rfl]
          omega
        apply BitVec.eq_of_toNat_eq
        rw [e5, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hsz2 : round8 (4 * pins.length) - 4 * (i + 1) = round8 (4 * pins.length) - 4 * i - 4 := by omega
      delta FrameB RoomU LPart
      dsimp only
      rw [words9 hrbx.symm hwl, RecC, hw5, hw6, hK, ← hS, ← hB, words_halves b ws,
        words32_eq b (halves ws)]
      rw [hu32s, IbList, WordList.words32_append, X86WP.Heap.pointsToWords32_cons,
        X86WP.Heap.pointsToWords32_nil, sepConj_emp, hlenu, hlen1, haddr, haddr2, hsz2]
      simp only [IbList] at hm
      xsep hm
    · show 4 + (pins.length - (i + 1)) < 4 + (pins.length - i)
      omega

end ConLecheX86.F2.Prove.F11.Iota.PA
