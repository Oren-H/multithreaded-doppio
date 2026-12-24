import ConLecheX86.F2.Prove.F11.G4.P0bRCalls
import ConLecheX86.F2.Prove.F11.G4.P0bRPvLib
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCLFacts
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bCuts
import ConLecheX86.F2.Prove.F11.G4.P0bGFacts
import ConLecheX86.F2.Prove.F11.G4.P0bRofLend
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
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
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0bRCalls
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open ConLecheX86.Prove.F11.G4.P0b
open ConLecheX86.Prove.F11.G4.P0b
open ConLecheX86.F2.Prove.F11.G4.P0b ConLecheX86.F2.Prove.F11.G4.P0bCuts
open ConLecheX86.Prove.F11.G4.P0bCuts hiding clCode clM clR gSlots grM nF rP
open ConLecheX86.Prove.F11.G4.P0bCuts hiding clCode clM clR gSlots grM nF rP
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.P0bCode (code)

private theorem anLen_of {L r d : Nat} (hd : d = 0) (h : r = L) : L = r - d := by lia

set_option linter.unusedSectionVars false

variable [XHost] (T : TierI)

/-! ## Helpers of `calls_end` -/

section CallsEndLib

/-- H's words: its first `l` (in the heap layer's form, lent to `mk_app_n`) and the rest. -/
theorem h_split (L : BitVec 64) (w : List (BitVec 32)) (l : Nat) :
    ConLecheX86.Prove.Store.pointsToWords32 L w =
      X86WP.Heap.pointsToWords32 L (w.take l) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (L + BitVec.ofNat 64 (4 * (w.take l).length)) (w.drop l) := by
  conv => lhs; rw [← List.take_append_drop l w]
  rw [ConLecheX86.Prove.Store.pointsToWords32_append, w32_eq]

omit [XHost] in
/-- A u32 list's values from its elements. -/
theorem map_toNat_eq' {w : List (BitVec 32)} {p : List Handle} (hl : w.length = p.length)
    (h : ∀ j, j < p.length → (w.getD j 0#32).toNat = p.getD j 0) : w.map BitVec.toNat = p := by
  apply List.ext_getElem (by rw [List.length_map, hl])
  intro j h1 h2
  have := h j h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this
  rw [List.getElem_map]; exact this

omit [XHost] in
/-- A handle in `eax`, zero-extended (`movl %eax, %edi`). -/
theorem w32_of_lt {x : BitVec 64} {v : Nat} (h : x.toNat = v) (hv : v < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 x)).toNat = v := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h]; lia

/-- An owned u32 list with its facts is P1's `HsOut`. -/
theorem hsOut_of {L : BitVec 64} {hs : List Handle} {vs : List (BitVec 32)}
    (h : vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)) : X86WP.Heap.pointsToWords32 L vs ⊢ P1.HsOut L hs := by
  unfold P1.HsOut
  refine entails_trans ?_ (sepExists_intro (P := fun vs : List (BitVec 32) =>
    ⌜vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)⌝ ∗ X86WP.Heap.pointsToWords32 L vs) vs)
  exact pure_intro h

/-- **The room at `cp1`**: the records of `calls` (`A ∗ B ∗ C ∗ D` with the rest `J` are `[art, grt)`), the
slot variable's bytes `[grt, rt1)`, and `ib_alloc (4 n)`'s bytes at `rt1` are
`[art, rt1 + round8 (4 n))`. -/
theorem cp_room {A B C D J : SepProp} {art grt rt1 : BitVec 64} {ws : List (BitVec 32)} {n : Nat}
    (hJ : (A ∗ B ∗ C ∗ D) ∗ J ⊢ memRegion art (grt.toNat - art.toNat))
    (hw : ws.length = n) (hn : round8 (4 * n) ≤ 2 ^ 64)
    (h1 : art.toNat ≤ grt.toNat) (h2 : grt.toNat ≤ rt1.toNat)
    (h3 : (rt1 + BitVec.ofNat 64 (round8 (4 * n))).toNat = rt1.toNat + round8 (4 * n)) :
    (A ∗ ConLecheX86.Prove.Store.pointsToWords32 rt1 ws) ∗
        ((B ∗ C ∗ D) ∗ J ∗ memRegion grt (rt1.toNat - grt.toNat) ∗
          memRegion (rt1 + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n)) ⊢
      memRegion art ((rt1 + BitVec.ofNat 64 (round8 (4 * n))).toNat - art.toNat) := by
  have hB : ConLecheX86.Prove.Store.pointsToWords32 rt1 ws ∗
      memRegion (rt1 + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n) ⊢ memRegion rt1 (round8 (4 * n)) := by
    rw [alloc_words rt1 n hn]
    refine entails_trans ?_ (sepExists_intro ws)
    exact pure_intro hw
  rw [← region_join (a := art) (b := rt1) (c := rt1 + BitVec.ofNat 64 (round8 (4 * n))) (by lia) (by lia),
    ← region_join h1 h2, show (rt1 + BitVec.ofNat 64 (round8 (4 * n))).toNat - rt1.toNat = round8 (4 * n) by lia]
  rw [show ∀ (A W B C D J M P : SepProp), (A ∗ W) ∗ ((B ∗ C ∗ D) ∗ J ∗ M ∗ P) =
      (((A ∗ B ∗ C ∗ D) ∗ J) ∗ M) ∗ (W ∗ P) from fun A W B C D J M P => by ac_rfl]
  exact sepConj_mono (sepConj_mono_left hJ) hB

omit [XHost] in
/-- The low half of a word as a handle. -/
theorem w32_of_lt' {x : BitVec 64} {v : Nat} (h : x.toNat = v) (hv : v < 2 ^ 32) :
    (BitVec.setWidth 32 x).toNat = v := by
  rw [BitVec.toNat_setWidth, h]; lia

end CallsEndLib

/-- A 32-bit load at the lower or the upper half of a word of a read-only list, stated with its access right before its step. -/
theorem wpS_ro32 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {a ea : BitVec 64} {ws : List (BitVec 64)} {v : BitVec 32} (i o : Nat) (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F)
    (he : ea = a + BitVec.ofNat 64 (8 * i + o)) (hi : i < ws.length) (ho : o + 4 ≤ 8)
    (hv : BitVec.setWidth 32 (ws.getD i 0#64 >>> (8 * o)) = v) (hacc : RdOK ea 4)
    (k : MemRd (Satisfies P) ea .W32 v → RdOK ea 4 → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := by
  refine k ?_ hacc
  rw [ConLecheX86.WordArrays.wordsRO_split a ws i hi, ConLecheX86.WordArrays.ofNat_mul8, SepProp.sepConj_left_comm, sepConj_assoc] at h
  have h1 := MemRd.of_pts64RO_at (w := .W32) (off := o) h ho
  rw [wordOfBytes_bytesW64 _ _ _ ho] at h1
  rw [← hv, he, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc]
  exact h1

/-- A 64-bit load of a word of a read-only list, stated with its access right before its step. -/
theorem wpS_ro64 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {a ea : BitVec 64} {ws : List (BitVec 64)} (i : Nat) (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (he : ea = a + BitVec.ofNat 64 (8 * i))
    (hi : i < ws.length) (hacc : RdOK ea 8)
    (k : MemRd (Satisfies P) ea .W64 (ws.getD i 0#64) → RdOK ea 8 → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := by
  refine k ?_ hacc
  rw [ConLecheX86.WordArrays.wordsRO_split a ws i hi, ConLecheX86.WordArrays.ofNat_mul8, SepProp.sepConj_left_comm, sepConj_assoc] at h
  rw [he]
  exact MemRd.of_pts64RO h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The region `calls` at the last field** (`g.i = nF`): the body made, A allocated, to the cut `cp1`. -/
theorem calls_end {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsv : (ConLecheX86.F2.Prove.F11.G4.P1.slotVarC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_slot_var"))
    (han : (mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GG T) (hgi : g.i = nF T a) :
    (gcuts T nd a R ra t).Region ((genRuleC T nd).Outcome 0 a R ra t) (.calls g) := by
  have hk' := gCode_of hk
  xenter hk'
  obtain ⟨⟨htsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hlwl, hlw0⟩,
    ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, ⟨hs, hhit, hnohit, hfvl, hwsl, hfvlive, hwslive, hlw1⟩,
    hlw7, hile, hpvl, hpvlive, hlw6, hihl, hihlive, hw32l, hinH, hpre32, hdone⟩ := hpre
  obtain ⟨-, -, ⟨hdi, hsi, hdx, hcx, hr8, hr9, hnrc, hn32, hlvls, hglive, hcct, hnames⟩, hrep0, hφt, hlim, hneed, hroom0⟩ :=
    id hargs
  obtain ⟨hka0, hra0, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 224) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs152 : s.regs.rsp.toBitVec.toNat + 152 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 152) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := harea.2.1
    lia
  have hts : t.regs.rsp.toBitVec - 152#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 152) (by lia)
  rw [hts] at hsr hsw
  simp only [gMem, gFrameMem, genRuleSig, GRO, GROw, CctRO, P2.RoomHas]
  rw [← hbx, ← hbp]
  refine wpS_sat_ex (by
    conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _) (fun J => ?_)
  refine wpS_sat_ex (by exact entails_refl _) (fun cw => ?_)
  refine wpS_pd (by xpd) (fun hG => ?_)
  refine wpS_pd (by xpd) (fun hC => ?_)
  refine wpS_pd (by xpd) (fun hJ => ?_)
  simp only [callsRm, P1.HsOut]
  refine wpS_sat_ex (by
    conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _) (fun vP => ?_)
  refine wpS_sat_ex (by exact entails_refl _) (fun vW => ?_)
  refine wpS_sat_ex (by exact entails_refl _) (fun vF => ?_)
  refine wpS_pd (by xpd) (fun hF => ?_)
  refine wpS_pd (by xpd) (fun hW => ?_)
  refine wpS_pd (by xpd) (fun hP => ?_)
  obtain ⟨hgok, hrdG, hslots, hfits, hrdRD, hrdSA⟩ := hG
  obtain ⟨hcw, hrdx, hrdk⟩ := hC
  have hcwl : cw.length = 3 := hcw.len
  have hgwl : a.a.q.gw.length = 8 := hgok.len
  have hkl : a.a.x.kinds.length = nF T a := hcw.nkinds
  have hvFl : vF.length = nF T a := by rw [← hfvl, ← hF.1, List.length_map]
  have hvWl : vW.length = nF T a := by rw [← hwsl, ← hW.1, List.length_map]
  have hvPl : vP.length = rP T a := by rw [← hpvl, ← hP.1, List.length_map]
  have hnF : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = nF T a := by
    have h1 := hcw.nf
    simp only [hi32] at h1
    rw [BitVec.toNat_setWidth, h1]
    show a.a.x.nF % 2 ^ 64 = a.a.x.nF
    have := (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)).isLt
    rw [h1] at this; lia
  have hnF32 : nF T a < 2 ^ 32 := by
    have h1 := hcw.nf
    have := (hi32 cw 0).isLt
    rw [h1] at this; exact this
  rw [h_split (g.lw.getD 5 0#64) g.w32 g.ihs.length]
  xstep 2
  refine wpS_ro32 (a := s.regs.rbp.toBitVec) (ws := cw) (ea := s.regs.rbp.toBitVec + 4#64) (v := BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) 0 4 (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (by decide) rfl
    (RdOK.within hrdx (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hl1 ha1 => ?_)
  xstep 3
  rotate_right 1
  ·
    rename_i hne
    exfalso
    have h1 := beq_eq_false_iff_ne.1 hne
    exact h1 (BitVec.eq_of_toNat_eq (by rw [hlw7, hnF, hgi]))
  ·
    xrun hk'
    have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 160) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    have hracc : IbRoomAcc a.S g.rt a.rl := roomAcc_up hra0 hrt hroom.le2
    have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
    have hB' : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
    have hs32 : g.s < 2 ^ 32 := by
      have h := hfits.2.1
      rw [hslots] at h
      exact Nat.lt_trans hs h
    have hrP32 : rP T a < 2 ^ 32 := by
      have h1 := hgok.npre
      have := (hi32 a.a.q.gw 6).isLt
      rw [h1] at this; exact this
    have hGall : GOK a.a.g a.a.q.gw ∧ RdOK s.regs.rbx.toBitVec 64 ∧ a.a.q.rd.slots = a.a.g.slots ∧
        G4T.MinorSlot.RdFits a.a.q.rd a.a.q.Ps ∧ RdOK (gRD a.a.q.gw) 24 ∧
        RdOK a.a.q.SA (24 * a.a.q.rd.slots.length) := ⟨hgok, hrdG, hslots, hfits, hrdRD, hrdSA⟩
    have htk : (g.w32.take g.ihs.length).map BitVec.toNat = g.ihs := by
      apply map_toNat_eq' (by rw [List.length_take]; lia)
      intro j hj
      rw [← hpre32 j hj, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
    have hrdH : RdOK (g.lw.getD 5 0#64) (4 * (g.w32.take g.ihs.length).length) := by
      obtain ⟨hH1, hH2⟩ := hinH
      have := hroom.le2
      refine RdOK.of_wr (hra0.2.2.2.within ?_)
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; lia), List.length_take]
      lia
    xcallI hsv with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
        ⟨s.regs.rbx.toBitVec, a.a.g, a.a.q, g.s⟩⟩ : IArgs T P1.GA) (frame := F1)
    case hmem =>
      delta IAt P1.slotVarSig; dsimp only; simp only [GRO, GROw]
      rw [pure_sepConj_of_true hGall]
      xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hregs => exact ⟨rfl, hlw1, hs32⟩
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + (nd + 16) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hracc
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · xdropC hm'
    case hret =>
      intro s1 v1 σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
      delta IAt P1.slotVarSig
      dsimp only
      simp only [GRO, GROw]
      rw [pure_sepConj_of_true hGall]
      have hv1 : v1 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hres1.2
      have hfv1 : ∀ c ∈ g.fvs, LiveE σ1.store c := fun c hc => (hfvlive c hc).ext hext1
      have hMk1 := And.intro hM1 True.intro
      clear hM1
      xstep 3
      refine wpS_ro32 (a := s.regs.rbp.toBitVec) (ws := cw) (ea := s.regs.rbp.toBitVec + 4#64) (v := BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) 0 4 (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (by decide) rfl
        (RdOK.within hrdx (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hl2 ha2 => ?_)
      xstep 1
      xcallKL2 T.cells_noRO han with
        (@ConLecheX86.F2.Prove.F7.KArgs.mk T.V AnA a.S a.B a.fe x1 σ1 φ1 false a.lo a.lim ⟨v1, g.lw.getD 2 0#64, 0, g.fvs⟩)
        (X86WP.Heap.pointsToWords32 (g.lw.getD 2 0#64) vF)
        (ConLecheX86.Prove.F9.pointsToWords32RO (g.lw.getD 2 0#64) vF) emp (frame := F2)
      case hl => exact RofLend.lends_w32 _ _
      case hx =>
        show _ ⊢ HsRO (g.lw.getD 2 0#64 + BitVec.ofNat 64 (4 * 0)) g.fvs
        rw [show g.lw.getD 2 0#64 + BitVec.ofNat 64 (4 * 0) = g.lw.getD 2 0#64 by simp]
        exact RofLend.hsRO_of_words hF.1 hF.2
      case hdup => rw [sepConj_emp]; exact entails_refl _
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        xent
      case h14 => exact hS'
      case h15 => exact hB'
      case hregs =>
        refine ⟨w32_of_lt hres1.1 hv1, rfl, by first | rfl | simp, ?_, hres1.2, hfv1⟩
        refine anLen_of (by first | rfl | simp) ?_
        rw [hfvl]; exact hnF
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
      case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hka1
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · xdropC hm'
      case hret =>
        intro s2 v2 σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        have hv2 : v2 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hres2.2
        have hih2 : ∀ c ∈ g.ihs, LiveE σ2.store c := fun c hc => ((hihlive c hc).ext hext1).ext hext2
        have hMk2 := And.intro hM2 True.intro
        clear hM2
        xrun hk'
        xcallKL2 T.cells_noRO han with
          (@ConLecheX86.F2.Prove.F7.KArgs.mk T.V AnA a.S a.B a.fe x2 σ2 φ2 false a.lo a.lim ⟨v2, g.lw.getD 5 0#64, 0, g.ihs⟩)
          (X86WP.Heap.pointsToWords32 (g.lw.getD 5 0#64) (g.w32.take g.ihs.length))
          (ConLecheX86.Prove.F9.pointsToWords32RO (g.lw.getD 5 0#64) (g.w32.take g.ihs.length)) emp
          (frame := F3)
        case hl => exact RofLend.lends_w32 _ _
        case hx =>
          show _ ⊢ HsRO (g.lw.getD 5 0#64 + BitVec.ofNat 64 (4 * 0)) g.ihs
          rw [show g.lw.getD 5 0#64 + BitVec.ofNat 64 (4 * 0) = g.lw.getD 5 0#64 by simp]
          exact RofLend.hsRO_of_words htk hrdH
        case hdup => rw [sepConj_emp]; exact entails_refl _
        case hmem =>
          simp only [ConLecheX86.F2.Prove.F7.KAt]
          xent
        case h14 => exact hS'
        case h15 => exact hB'
        case hregs =>
          refine ⟨w32_of_lt hres2.1 hv2, rfl, by first | rfl | simp, ?_, hres2.2, hih2⟩
          refine anLen_of (by first | rfl | simp) ?_
          show (g.lw.getD 6 0#64).toNat = g.ihs.length
          lia
        case hrep => exact hrep2
        case hn => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))
        case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))
        case hlo => exact hlim
        case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hacc => exact ConLecheX86.F2.Prove.F7.KAcc.of_geom hka1 hgeo2
        case hxacc => trivial
        case harea => exact harea'
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · xdropC hm'
        case hret =>
          intro s3 v3 σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
          simp only [ConLecheX86.F2.Prove.F7.KAt]
          have hv3 : v3 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 hres3.2
          have hMk3 := And.intro hM3 True.intro
          clear hM3
          have hnp : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32))).toNat = rP T a := by
            have h1 := hgok.npre
            simp only [hi32] at h1
            rw [BitVec.toNat_setWidth, h1]
            show a.a.g.pre.length % 2 ^ 64 = a.a.g.pre.length
            have := (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32)).isLt
            rw [h1] at this; lia
          have hn4 : ((BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) +
              BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32))) <<< 2).toNat =
              4 * (rP T a + nF T a) := by
            rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, hnp, hnF, Nat.shiftLeft_eq]
            lia
          xstep 1
          refine wpS_ro32 (a := s.regs.rbx.toBitVec) (ws := a.a.q.gw) (ea := s.regs.rbx.toBitVec + 52#64) (v := BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32)) 6 4 (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (by decide) rfl
            (RdOK.within hrdG (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hl3 ha3 => ?_)
          xstep 1
          refine wpS_ro32 (a := s.regs.rbp.toBitVec) (ws := cw) (ea := s.regs.rbp.toBitVec + 4#64) (v := BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) 0 4 (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (by decide) rfl
            (RdOK.within hrdx (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hl4 ha4 => ?_)
          xstep 3
          have hr0 := s.regs.rsp.toBitVec.isLt
          have hlo' : s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = a.lo := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
          have hr8b : round8 (4 * (rP T a + nF T a)) ≤ 2 ^ 64 := by unfold round8; lia
          xcallRe hal with (⟨a.rb, rt1, a.rl⟩ : AllocArgs)
          case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
          case hroom => lia
          case hD => lia
          case hmem =>
            simp only [Reg64s.get64, ibAllocC, callEntry_r14', F7.callEntry_r14]
            rw [hlo', hS']
            xent
          case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
          case hdf => first | rfl | exact hdf
          case hargs => exact hroom1
          case hacc =>
            show IbRoomAcc _ _ _
            simp only [callEntry_r14', F7.callEntry_r14]
            rw [hS']; exact roomAcc_up hra0 (Nat.le_trans hrt hrt1) hroom1.le2
          case hstk =>
            have := (harea.below (n := 160) (by lia)).guard (slack := 0) (by
              rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
            simp only [Reg64s.get64]
            rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
              at this
          case hend =>
            intro ra' a' s' hg hm'
            refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
            · rw [F7.callEntry_r14]; exact h14
            · rw [F7.callEntry_r15]; exact h15
            · exact end_any' hm' (by xent)
          case hret =>
            intro s4 hres
            obtain ⟨hrax, -⟩ := hres
            have hrax' : s4.regs.rax.toBitVec = rt1 := hrax
            refine wpS_sat_pure (by
              conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
              exact entails_refl _) (fun hal1 => ?_)
            simp only [Reg64s.get64, F7.callEntry_r14, callEntry_rdi, callEntry_r14', callEntry_rdi', hn4] at hal1 ⊢
            rw [hlo', hS', alloc_words rt1 (rP T a + nF T a) hr8b]
            simp only [sepExists_sepConj_left, sepExists_sepConj_right]
            refine wpS_sat_ex (entails_refl _) fun wsA => ?_
            refine wpS_pd (by xpd) (fun hwsA => ?_)
            have hroom1' : IbRoomOK a.rb rt1 a.rl := hroom1
            have hrt1' : g.rt.toNat ≤ rt1.toNat := hrt1
            have hrl8 := hroom1'.al_lim
            have hrt8 := hroom1'.al_top
            have hrtl := hroom1'.le2
            have hal1' := hal1.1
            obtain ⟨hroom8, ht8⟩ := roomOK_alloc hroom1' (n := round8 (4 * (rP T a + nF T a)))
              (by unfold round8; lia) (by unfold round8; lia)
            have hq2 : ((g.lw.set 11 (putW (g.lw.getD 11 0#64) 0 Width.W32 (BitVec.setWidth 32 s3.regs.rax.toBitVec))).set 9 s4.regs.rax.toBitVec).getD 2 0#64 = g.lw.getD 2 0#64 := by
              rw [getD_set_ne' (by decide), getD_set_ne' (by decide)]
            have hq9 : ((g.lw.set 11 (putW (g.lw.getD 11 0#64) 0 Width.W32 (BitVec.setWidth 32 s3.regs.rax.toBitVec))).set 9 s4.regs.rax.toBitVec).getD 9 0#64 = s4.regs.rax.toBitVec := by
              rw [getD_set_eq' (by simp only [List.length_set]; lia)]
            have hq9' := hq9.trans hrax'
            xstep 1
            refine wpS_ro64 (a := s.regs.rbx.toBitVec) (ws := a.a.q.gw) (ea := s.regs.rbx.toBitVec + 56#64) 7 (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (RdOK.within hrdG (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hl5 ha5 => ?_)
            xrun hk'
            xcut (.cp1 ⟨σ3, x3, φ3, rt1 + BitVec.ofNat 64 (round8 (4 * (rP T a + nF T a))), ((g.lw.set 11 (putW (g.lw.getD 11 0#64) 0 Width.W32 (BitVec.setWidth 32 s3.regs.rax.toBitVec))).set 9 s4.regs.rax.toBitVec), g.s, g.fvs, g.ws,
              g.pv, [v3], 0, wsA, g.t, g.tele, g.xs, g.idx, g.iw⟩)
            case pre =>
              have hlwq : ((g.lw.set 11 (putW (g.lw.getD 11 0#64) 0 Width.W32 (BitVec.setWidth 32 s3.regs.rax.toBitVec))).set 9 s4.regs.rax.toBitVec).length = 15 := by simp only [List.length_set]; exact hlwl
              refine ⟨⟨htsp, hbx, hbp, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
                  ⟨s0, hs0, hargs, hacc⟩, hal16, hlwq, ?_⟩,
                ⟨hrep3, ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2))
                    (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3), ConLecheX86.F2.Prove.F7.KAcc.of_geom (ConLecheX86.F2.Prove.F7.KAcc.of_geom hka1 hgeo2) hgeo3,
                  ((hext.trans hext1).trans hext2).trans hext3,
                  Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)), (ConLecheX86.F2.Prove.F7.KPadsKept.trans ((hext.trans hext1).trans hext2) hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext.trans hext1) hext2 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk) hext2_pk) hext3_pk), ?_, hroom8⟩,
                ⟨hs, hhit, hnohit, hfvl, hwsl, fun h hh => (((hfvlive h hh).ext hext1).ext hext2).ext hext3,
                  fun h hh => (((hwslive h hh).ext hext1).ext hext2).ext hext3, ?_⟩,
                ?_, Nat.zero_le _, ?_, rfl, hwsA, ?_, fun j hj => absurd hj (Nat.not_lt_zero _), ?_, hres3.2, ?_⟩
              · rw [getD_set_ne' (by decide), getD_set_ne' (by decide)]; exact hlw0
              · show a.rt.toNat ≤ (rt1 + BitVec.ofNat 64 (round8 (4 * (rP T a + nF T a)))).toNat
                rw [ht8]; lia
              · rw [getD_set_ne' (by decide), getD_set_ne' (by decide)]; exact hlw1
              · rfl
              · rw [getD_set_eq' (by simp only [List.length_set]; lia)]
              · rw [getD_set_eq' (by simp only [List.length_set]; lia), hrax']
                refine ⟨Nat.le_trans hrt hrt1, ?_⟩
                rw [ht8]; unfold round8; lia
              · rw [getD_set_ne' (by decide), getD_set_eq' (by lia), ConLecheX86.Prove.Walk.lo_putW0]
                exact w32_of_lt' hres3.1 hv3
              · obtain ⟨hM1, -⟩ := hMk1
                obtain ⟨hM2, -⟩ := hMk2
                obtain ⟨hM3, -⟩ := hMk3
                have hd := hdone
                rw [hgi, grFromCalls_end] at hd
                exact GDone.of_eq T hd (grTail_run T a g.s g.fvs g.ihs hM1 hM2 hM3)
            case mem =>
              have hJ' : cpRm T (⟨σ3, x3, φ3, rt1 + BitVec.ofNat 64 (round8 (4 * (rP T a + nF T a))), ((g.lw.set 11 (putW (g.lw.getD 11 0#64) 0 Width.W32 (BitVec.setWidth 32 s3.regs.rax.toBitVec))).set 9 s4.regs.rax.toBitVec), g.s, g.fvs, g.ws, g.pv, [v3], 0, wsA, g.t, g.tele, g.xs, g.idx, g.iw⟩ : GG T) ∗ ((X86WP.Heap.pointsToWords32 (g.lw.getD 3 0#64) vW ∗ X86WP.Heap.pointsToWords32 (g.lw.getD 4 0#64) vP ∗ X86WP.Heap.pointsToWords32 (g.lw.getD 5 0#64) (g.w32.take g.ihs.length) ∗ ConLecheX86.Prove.Store.pointsToWords32 (g.lw.getD 5 0#64 + BitVec.ofNat 64 (4 * (g.w32.take g.ihs.length).length)) (g.w32.drop g.ihs.length)) ∗ J ∗ memRegion g.rt (rt1.toNat - g.rt.toNat) ∗ memRegion (rt1 + BitVec.ofNat 64 (4 * (rP T a + nF T a))) (round8 (4 * (rP T a + nF T a)) - 4 * (rP T a + nF T a))) ⊢ memRegion a.rt ((rt1 + BitVec.ofNat 64 (round8 (4 * (rP T a + nF T a)))).toNat - a.rt.toNat) := by
                simp only [cpRm]
                rw [hq2, hq9']
                refine entails_trans (sepConj_mono_right ?_) (cp_room hJ hwsA hr8b hrt hrt1 ht8)
                refine sepConj_mono_left ?_
                rw [h_split (g.lw.getD 5 0#64) g.w32 g.ihs.length]
                exact sepConj_mono (hsOut_of hW) (sepConj_mono (hsOut_of hP) (entails_refl _))
              simp only [gMem, gFrameMem, genRuleSig, GRO, GROw]
              rw [← hbx, ← hbp, pure_sepConj_of_true hGall, P0bRPv.roomHas_sub, P0bRPv.cctRO_sub]
              simp only [sepExists_sepConj_left, sepExists_sepConj_right]
              refine P0bRPv.sat_ex.2 ⟨⟨((X86WP.Heap.pointsToWords32 (g.lw.getD 3 0#64) vW ∗ X86WP.Heap.pointsToWords32 (g.lw.getD 4 0#64) vP ∗ X86WP.Heap.pointsToWords32 (g.lw.getD 5 0#64) (g.w32.take g.ihs.length) ∗ ConLecheX86.Prove.Store.pointsToWords32 (g.lw.getD 5 0#64 + BitVec.ofNat 64 (4 * (g.w32.take g.ihs.length).length)) (g.w32.drop g.ihs.length)) ∗ J ∗ memRegion g.rt (rt1.toNat - g.rt.toNat) ∗ memRegion (rt1 + BitVec.ofNat 64 (4 * (rP T a + nF T a))) (round8 (4 * (rP T a + nF T a)) - 4 * (rP T a + nF T a))), hJ'⟩, P0bRPv.sat_ex.2 ⟨⟨cw, hcw, hrdx, hrdk⟩, ?_⟩⟩
              dsimp only
              simp only [cpRm]
              rw [hq2, hq9', P0bRPv.hsOut_sub (g.lw.getD 2 0#64) g.fvs]
              simp only [sepExists_sepConj_left, sepExists_sepConj_right]
              refine P0bRPv.sat_ex.2 ⟨⟨vF, hF⟩, ?_⟩
              dsimp only
              xsep hm
            case meas =>
              show 2 ^ 33 + rP T a - 0 < callsMeas T a g.i
              unfold callsMeas
              lia

end ConLecheX86.F2.Prove.F11.G4.P0bRCalls
