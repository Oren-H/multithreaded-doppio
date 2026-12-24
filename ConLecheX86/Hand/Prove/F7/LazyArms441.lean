import ConLecheX86.F2.Prove.F7.Lazy
import ConLecheX86.Hand.Prove.F7.LazyInCode
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Lazy
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.Loop

/-- A 32-bit move keeps a value below `2 ^ 32`. -/
theorem ld_zext32 {r : BitVec 64} {v : Nat} (h : r.toNat = v) (hv : v < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = v := by
  simp only [BitVec.toNat_setWidth]; lia

section Exits

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

/-! ## The model: the step's result in the loop's tail -/

theorem full_cont {n : Nat} {x : KArgs V HHD} {t : MachineData} {y : KArgs V HHD} {g : G V} {σc : RState}
    {a' b' j : Nat} (hctx : Ctx V K UW n x t y g) (hM : Mdl V K UW n y = .ok (.cont a' b' j, σc)) (hj : j ≤ g.m) :
    full V K UW n x x.σ = lazyLoopHF2 x.e (K x.fe n x.e) x.fe (UW x.e (K x.fe n x.e) x.fe) (codedH x.fe) x.a.d (g.m - j) a' b' σc := by
  obtain ⟨rfl, -, -, -, -, -, -, -, -, -, hfull⟩ := hctx
  rw [hfull]; exact tl_cont hM hj

theorem full_done {n : Nat} {x : KArgs V HHD} {t : MachineData} {y : KArgs V HHD} {g : G V} {σc : RState} {b : Bool} {j : Nat}
    (hctx : Ctx V K UW n x t y g) (hM : Mdl V K UW n y = .ok (.done b j, σc)) (hj : j ≤ g.m) :
    full V K UW n x x.σ = .ok (.verdict b, σc) := by
  obtain ⟨rfl, -, -, -, -, -, -, -, -, -, hfull⟩ := hctx
  rw [hfull]; exact tl_done hM hj

theorem full_unknown {n : Nat} {x : KArgs V HHD} {t : MachineData} {y : KArgs V HHD} {g : G V} {σc : RState}
    (hctx : Ctx V K UW n x t y g) (hM : Mdl V K UW n y = .ok (.unknown, σc)) :
    full V K UW n x x.σ = .ok (.unknown g.a g.b, σc) := by
  obtain ⟨rfl, -, -, -, -, -, -, -, -, -, hfull⟩ := hctx
  rw [hfull]; exact tl_unknown hM

/-- A state reached by the step stands for the image, grew from the entry's, and its fuel is below the entry's and
the loop's. -/
theorem ctx_later {n : Nat} {x : KArgs V HHD} {t : MachineData} {y : KArgs V HHD} {g : G V} {σc : RState}
    {xc : KImg V} {φc : Nat} (hctx : Ctx V K UW n x t y g)
    (hlat : ConLecheX86.F2.Prove.F7.Step.Later V y σc xc φc) :
    KRep V x.fe xc σc ∧ KGeom V x.x xc ∧ x.σ.store.Ext σc.store ∧ φc ≤ x.φ ∧
      ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img ∧ φc + 1 ≤ g.m := by
  obtain ⟨rfl, -, -, -, -, hgeo, hext, hφx, hext_pk, hφm, -⟩ := hctx
  obtain ⟨hrep', hgeo', hext', hφ', hext_pk', -⟩ := hlat
  exact ⟨hrep', hgeo.trans hgeo', hext.trans hext', Nat.le_trans hφ' hφx,
    ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext' hext_pk hext_pk', Nat.le_trans (Nat.add_le_add_right hφ' 1) hφm⟩

theorem iter_of_cont {n : Nat} {x : KArgs V HHD} {t : MachineData} {y : KArgs V HHD} {g : G V} {s : MachineData}
    {σc : RState} {xc : KImg V} {φc a' b' j : Nat} {w0 w8 : BitVec 64}
    (hctx : Ctx V K UW n x t y g) (h13 : s.regs.r13 = t.regs.r13) (hcom : ConLecheX86.F2.Prove.F7.Step.Com V n y t s)
    (hM : Mdl V K UW n y = .ok (.cont a' b' j, σc)) (hj : φc + j ≤ y.φ)
    (hlat : ConLecheX86.F2.Prove.F7.Step.Later V y σc xc φc)
    (hbx : s.regs.rbx.toBitVec.toNat = a') (hbp : s.regs.rbp.toBitVec.toNat = b')
    (hla : LiveE σc.store a') (hlb : LiveE σc.store b')
    (hz0 : ConLecheX86.F2.Prove.F7.Arm.HeadZ σc a' w0) (hz8 : ConLecheX86.F2.Prove.F7.Arm.HeadZ σc b' w8) :
    LoopRegs V n x t ⟨a', b', σc, xc, φc, g.m - j, w0, w8⟩ s ∧
      full V K UW n x x.σ = lazyLoopHF2 x.e (K x.fe n x.e) x.fe (UW x.e (K x.fe n x.e) x.fe) (codedH x.fe)
        x.a.d (g.m - j) a' b' σc ∧ LoopSl V ⟨a', b', σc, xc, φc, g.m - j, w0, w8⟩ := by
  have hjm : φc + 1 ≤ g.m - j ∧ j ≤ g.m := by
    have h1 := hctx.2.2.2.2.2.2.2.2.2.1
    have h2 : y.φ = g.φ := by rw [hctx.1]
    lia
  have hfull := full_cont V K UW hctx hM hjm.2
  obtain ⟨hrep', hgeo', hext', hφ', hext_pk', hφm'⟩ := ctx_later V K UW hctx hlat
  obtain ⟨rfl, hφn, hφt, hlim, hacc, -, -, -, -, -, -⟩ := hctx
  obtain ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, -, -, -, -⟩ := hcom
  have hsl : cStackSlack = 331776 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  exact ⟨⟨by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by lia, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hφn, hφt, hlo, hlim,
    harea, hacc, hrep', hgeo', hext', hφ', hext_pk', hla, hlb, hjm.1⟩, hfull, hz0, hz8⟩

/-! ## The return from the step's frame -/

/-- **The return** of `lazy_delta` from the frame of 104 bytes below the return cell (the three saved words, the
word at 72, the word at 64, the eight slots given back to the stack area). -/
theorem ld_ret104 {n : Nat} {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t st : MachineData} {b w u : BitVec 64}
    {sl : List (BitVec 64)} (v : LazyResH) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hb : t.regs.rsp.toBitVec = b + 104#64) (hl : sl.length = 8) (h1 : x.lo.toNat ≤ b.toNat)
    (h2 : b.toNat + 112 ≤ 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : full V K UW n x x.σ = .ok (v, σ')) (hres : resLazyH v σ' st.noMem)
    (hrep : KRep V x.fe x' σ') (hgeo : KGeom V x.x x') (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ)
    (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ (((b + 104#64) ↦₆₄ ra.toBitVec) ∗ ((b + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((b + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((b + 72#64) ↦₆₄ w) ∗
      ((b + 64#64) ↦₆₄ u) ∗ (b ↦₆₄* sl)) ∗
      ((KCells V x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)) :
    (lazyLC V K UW n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  rw [lazyLC.outcome]
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' hrsp hdf hsaved hkept
    ⟨hM, hres, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  rw [hb]
  exact ConLecheX86.F2.Prove.F7.Step.ret_mem hl h1 h2 (SepProp.Satisfies.mono (sepConj_mono_left
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) hm)

/-! ## The regions -/

omit [XHost] in
/-- The frame's 80 bytes of slots: the eight slots, the word at 64, the word at 72. -/
theorem slots80 (b : BitVec 64) :
    memRegion b 80 = memRegion b 64 ∗ (memRegion (b + 64#64) 8 ∗ memRegion (b + 72#64) 8) := by
  rw [show (80 : Nat) = 64 + 16 from rfl, memRegion_split b 64 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : b + BitVec.ofNat 64 64 = b + 64#64 := rfl
  have e2 : b + 64#64 + BitVec.ofNat 64 8 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2]

omit [XHost] in
/-- The 64 bytes above slots 0 and 8: the six other slots, the word at 64, the word at 72. -/
theorem slots64 (b : BitVec 64) :
    memRegion (b + 16#64) 64 = memRegion (b + 16#64) 48 ∗ (memRegion (b + 64#64) 8 ∗ memRegion (b + 72#64) 8) := by
  have e0 : memRegion (b + 16#64) 64 = memRegion (b + 16#64) (48 + 16) := rfl
  rw [e0, memRegion_split _ 48 16 (by decide)]
  have e16 : memRegion (b + 16#64 + BitVec.ofNat 64 48) 16 = memRegion (b + 16#64 + BitVec.ofNat 64 48) (8 + 8) := rfl
  rw [e16, memRegion_split _ 8 8 (by decide)]
  have e1 : b + 16#64 + BitVec.ofNat 64 48 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 64#64 + BitVec.ofNat 64 8 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2]

omit [XHost] in
/-- Slots 0 and 8 and the 64 bytes above them, with what follows, are the frame's 80 bytes. -/
theorem slots_join (b w0 w8 : BitVec 64) (Q : SepProp) :
    ((b ↦₆₄ w0) ∗ ((b + 8#64) ↦₆₄ w8) ∗ memRegion (b + 16#64) 64 ∗ Q) ⊢ memRegion b 80 ∗ Q := by
  rw [show (80 : Nat) = 8 + 72 from rfl, memRegion_split b 8 72 (by decide),
    show (72 : Nat) = 8 + 64 from rfl, memRegion_split _ 8 64 (by decide)]
  have e1 : b + BitVec.ofNat 64 8 = b + 8#64 := rfl
  have e2 : b + 8#64 + BitVec.ofNat 64 8 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2]
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _))) ?_
  xent

/-- The memory at a cut of the step's body is the loop's at the step's new image and fuel: slots 0 and 8 are the
loop's two words, the six other slots and the words at 64 and 72 are the 64 bytes above them. -/
theorem loopMem_of_cut {n : Nat} {m : DataMem} {x y : KArgs V HHD} {t s : MachineData} {g : G V} {R : SepProp}
    {ra : Int64} {w u : BitVec 64} {sl : List (BitVec 64)} {xc : KImg V} {φc a' b' m' : Nat} {σ' : RState}
    (hctx : Ctx V K UW n x t y g) (hl : sl.length = 8)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64) (hm : m ⊨ CutMemL V y R ra t w u sl xc φc) :
    m ⊨ LoopMem V x R ra t ⟨a', b', σ', xc, φc, m', sl.getD 0 0#64, sl.getD 1 0#64⟩ s := by
  obtain ⟨rfl, -⟩ := hctx
  rcases sl with _ | ⟨v0, _ | ⟨v1, rest⟩⟩
  · simp at hl
  · simp at hl
  have hl6 : rest.length = 6 := by simp only [List.length_cons] at hl; lia
  simp only [CutMemL, FrameL, LoopMem, pointsToWords64_cons, List.getD_cons_zero, List.getD_cons_succ] at hm ⊢
  rw [← hsp] at hm
  have e8 : s.regs.rsp.toBitVec + 8#64 + 8#64 = s.regs.rsp.toBitVec + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e8] at hm
  have hw := ConLecheX86.F2.Prove.F7.Step.words_region (s.regs.rsp.toBitVec + 16#64) rest (by rw [hl6]; decide)
  rw [hl6] at hw
  rw [slots64]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_right (sepConj_mono_right hw))))))))) ?_
  xent

set_option maxHeartbeats 4000000 in
/-- **The step's result cut**: the answer in `eax` (and the pair in `rdx` for `.unknown`), the return. -/
theorem r_sout {k : Nat} (hk : XInfixAt code k) {n : Nat} (x : KArgs V HHD) (R : SepProp) (ra : Int64)
    (t : MachineData) (y : KArgs V HHD) (g : G V) (w u : BitVec 64) (sl : List (BitVec 64)) (σc : RState)
    (xc : KImg V) (φc : Nat) (v : LazyStepH) :
    (cuts V K UW n x R ra t).Region ((lazyLC V K UW n).Outcome 0 x R ra t) (.s y g w u (.out sl σc xc φc v)) := by
  cases v with
  | cont a' b' j =>
    xenter hk
    exact False.elim hpre.2.2.2.2.2.1
  | done b j =>
    cases b with
    | true =>
      xenter hk
      obtain ⟨hctx, h13, hcom, hlen, hMdl, hcost, hlat⟩ := hpre
      have hj : j ≤ g.m := by
        have h1 := hctx.2.2.2.2.2.2.2.2.2.1
        have h2 : y.φ = g.φ := by rw [hctx.1]
        have h3 : φc + j ≤ y.φ + 1 := hcost
        lia
      have hM := full_done V K UW hctx hMdl hj
      obtain ⟨hrep', hgeo', hext', hφ', hext_pk', -⟩ := ctx_later V K UW hctx hlat
      obtain ⟨rfl, -, -, -, -, -, -, -, -, -, -⟩ := hctx
      obtain ⟨hsp, hdf, hkept, h14, h15, -, -, -, -, hlo1, harea, -, -, -, -, -⟩ := hcom
      have hsl : cStackSlack = 331776 := rfl
      have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
      have hb : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 104#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
        rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      simp only [CutMemL, FrameL] at hmem ⊢
      rw [← hsp] at hmem ⊢
      obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by lia)
      rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
      xrun hk
      xend
      refine ld_ret104 V K UW (.verdict true) σc xc φc hb hlen
        (by have : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat := hlo1; lia)
        (by have := harea.2.1; lia) ?_ hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept hM ?_ hrep' hgeo' hext' hφ'
        hext_pk' hm
      · rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · first | rfl | decide | simp
    | false =>
      xenter hk
      obtain ⟨hctx, h13, hcom, hlen, hMdl, hcost, hlat⟩ := hpre
      have hj : j ≤ g.m := by
        have h1 := hctx.2.2.2.2.2.2.2.2.2.1
        have h2 : y.φ = g.φ := by rw [hctx.1]
        have h3 : φc + j ≤ y.φ + 1 := hcost
        lia
      have hM := full_done V K UW hctx hMdl hj
      obtain ⟨hrep', hgeo', hext', hφ', hext_pk', -⟩ := ctx_later V K UW hctx hlat
      obtain ⟨rfl, -, -, -, -, -, -, -, -, -, -⟩ := hctx
      obtain ⟨hsp, hdf, hkept, h14, h15, -, -, -, -, hlo1, harea, -, -, -, -, -⟩ := hcom
      have hsl : cStackSlack = 331776 := rfl
      have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
      have hb : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 104#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
        rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      simp only [CutMemL, FrameL] at hmem ⊢
      rw [← hsp] at hmem ⊢
      obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by lia)
      rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
      xrun hk
      xend
      refine ld_ret104 V K UW (.verdict false) σc xc φc hb hlen
        (by have : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat := hlo1; lia)
        (by have := harea.2.1; lia) ?_ hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept hM ?_ hrep' hgeo' hext' hφ'
        hext_pk' hm
      · rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · first | rfl | decide | simp
  | unknown =>
    xenter hk
    obtain ⟨hctx, h13, hcom, hlen, hMdl, ⟨hbx, hbp, hslh⟩, hlat⟩ := hpre
    have hM := full_unknown V K UW hctx hMdl
    obtain ⟨hrep', hgeo', hext', hφ', hext_pk', -⟩ := ctx_later V K UW hctx hlat
    have hextc := hlat.2.2.1
    obtain ⟨ha0, hb0, hfa0, hla0', hsa0, hfb0, hlb0', hsb0⟩ := hslh
    have hfa2 := appFnS_extH hextc _ hfa0
    have hfb2 := appFnS_extH hextc _ hfb0
    have hha2 := ConLecheX86.Prove.F7.LiveE.ext hextc hla0'
    have hhb2 := ConLecheX86.Prove.F7.LiveE.ext hextc hlb0'
    have hha32 : ha0 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep'.1.wf2 hha2
    have hhb32 : hb0 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep'.1.wf2 hhb2
    have hr8 : (sl.getD 0 0#64).toNat = ha0 := by
      rw [hsa0, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (show (ha0 : Nat) < 2 ^ 32 from hha32) (by decide))
    have hr9 : (sl.getD 1 0#64).toNat = hb0 := by
      rw [hsb0, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (show (hb0 : Nat) < 2 ^ 32 from hhb32) (by decide))
    obtain ⟨rfl, -, -, -, -, -, -, -, -, -, -⟩ := hctx
    obtain ⟨hsp, hdf, hkept, h14, h15, -, -, -, -, hlo1, harea, -, -, -, hla0, hlb0⟩ := hcom
    have hla2 : LiveE σc.store g.a := ConLecheX86.Prove.F7.LiveE.ext hextc hla0
    have hlb2 : LiveE σc.store g.b := ConLecheX86.Prove.F7.LiveE.ext hextc hlb0
    have ha32 : g.a < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep'.1.wf2 hla2
    have hb32 : g.b < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep'.1.wf2 hlb2
    have hbx' : s.regs.rbx.toBitVec.toNat = g.a := hbx
    have hbp' : s.regs.rbp.toBitVec.toNat = g.b := hbp
    have hsl : cStackSlack = 331776 := rfl
    have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
    have hb : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 104#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
      rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    simp only [CutMemL, FrameL] at hmem ⊢
    rw [← hsp] at hmem ⊢
    obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
    xrun hk
    xend
    refine ld_ret104 V K UW (.unknown g.a g.b) σc xc φc hb hlen
      (by have : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat := hlo1; lia)
      (by have := harea.2.1; lia) ?_ hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept hM
      ⟨rfl, ld_zext32 hbx' ha32, ld_zext32 hbp' hb32, ha32, hb32, hla2, hlb2, ⟨ha0, hfa2, hr8, hha2⟩, ⟨hb0, hfb2, hr9, hhb2⟩⟩
      hrep' hgeo' hext' hφ' hext_pk' hm
    · rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

set_option maxHeartbeats 4000000 in
theorem r_step {k : Nat} (hk : XInfixAt code k) {n : Nat} (x : KArgs V HHD) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G V) :
    (cuts V K UW n x R ra t).Region ((lazyLC V K UW n).Outcome 0 x R ra t) (.step g) := by
  xenter hk
  obtain ⟨⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hφn, hφt, hlim, hge, harea, hacc, hrep, hgeo,
    hext, hφx, hext_pk, hla, hlb, hφm⟩, hfull, hslw⟩ := hpre
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hsl : cStackSlack = 331776 := rfl
  have hwf := hrep.1.wf
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  have hspa := span_of_viewE hrep.1 hva
  have hacc0 : KAcc V x.S x.B g.xi := hacc.of_geom hgeo
  obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc0
  have hwB' : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [hB']; exact hwB
  have hst : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [hsp, BitVec.toNat_add]; rfl
    lia
  have hsp' : t.regs.rsp.toBitVec - 104#64 = s.regs.rsp.toBitVec := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec from hsp'] at hsr hsw
  have hctx : Ctx V K UW n x t (ConLecheX86.F2.Prove.F7.KArgs.next V x g.xi g.σ g.φ (⟨g.a, g.b, x.a.d⟩ : HHD)) g :=
    ⟨rfl, hφn, hφt, hge, hacc, hgeo, hext, hφx, hext_pk, hφm, hfull⟩
  simp only [LoopMem, KCells, StoreCells2] at hmem ⊢
  rw [← hB'] at hmem ⊢
  have e16 : s.regs.rsp.toBitVec + 16#64 = s.regs.rsp.toBitVec + 8#64 + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  xrunH hk
  ·
    have hnz : (g.w0 == 0#64) = false := by
      first | assumption | (rename_i hj; simpa [BitVec.and_self] using hj)
    obtain ⟨h0, hfa0, hr0, hlh0⟩ : ConLecheX86.F2.Prove.F7.Arm.HeadR g.σ g.a g.w0 := by
      rcases hslw.1 with h | h
      · rw [h] at hnz; exact absurd hnz (by decide)
      · exact h
    have h032 : @LT.lt Nat instLTNat h0 (2 ^ 32) := hlh0.lt32 hwf
    intro m' hm'
    rw [slots64, e16, memRegion_cells (s.regs.rsp.toBitVec + 72#64) 1 (by lia), cells_succ _ 0, cells_zero,
      memRegion_cells (s.regs.rsp.toBitVec + 64#64) 1 (by lia), cells_succ _ 0, cells_zero,
      memRegion_cells (s.regs.rsp.toBitVec + 8#64 + 8#64) 6 (by lia), cells_succ _ 5,
      cells_succ _ 4, cells_succ _ 3, cells_succ _ 2, cells_succ _ 1, cells_succ _ 0, cells_zero] at hm'
    obtain ⟨hh, hh1, hh2⟩ := hm'
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨w, u, v2, v3, v4, v5, v6, v7, hh1⟩ := hh1
    dsimp only at hh1
    have hm' : SepProp.Satisfies _ m' := ⟨hh, hh1, hh2⟩
    refine exit_cut (C := cuts V K UW n x R ra t)
      (Cut.s (ConLecheX86.F2.Prove.F7.KArgs.next V x g.xi g.σ g.φ (⟨g.a, g.b, x.a.d⟩ : HHD)) g w u
        (.haDone [g.w0, g.w8, v2, v3, v4, v5, v6, v7] h0)) rfl (M := fun m'' => m'' = m') ?_ m' rfl
    intro m'' e
    subst e
    refine ⟨⟨hctx, h13, ⟨⟨?_, hdf, hkept, h14, h15, h12, hS, hB, ?_, ?_, harea, hlim, Nat.le_trans hφx hφn,
      Nat.le_trans hφx hφt, hla, hlb⟩, rfl, hbx, hbp, hr0, hfa0, hlh0, hrep, hacc0⟩, hslw.2⟩, ?_, ?_⟩
    · show s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64
      rw [hsp']
    · show t.regs.rsp.toBitVec.toNat % 16 = 8
      lia
    · show x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat
      lia
    · show m'' ⊨ CutMemL V (ConLecheX86.F2.Prove.F7.KArgs.next V x g.xi g.σ g.φ (⟨g.a, g.b, x.a.d⟩ : HHD)) R ra t w u
        [g.w0, g.w8, v2, v3, v4, v5, v6, v7] g.xi g.φ
      simp only [CutMemL, FrameL, KCells, StoreCells2, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
      rw [hsp', ← hB']
      xsep hm'
    · show 2 ^ 36 * (3 * g.φ) + 1 + (2 ^ 33 + 1 + h0) < 2 ^ 36 * (3 * g.φ + 1)
      lia
  ·
    have h5 := ‹(BitVec.setWidth 8 (g.xi.img.us.getD _ 0#32) == 5#8) = false›
    have h5' : (BitVec.setWidth 8 (g.xi.img.us.getD g.a 0#32) == 5#8) = false := by
      first | (rw [hbx] at h5; exact h5) | exact h5
    have hna : ∀ f z, va ≠ .app f z := fun f z he =>
      ConLecheX86.F2.Prove.F7.Step.notApp_of_tag8 hrep.1.arena hla h5' f z (by rw [hva, he])
    have hself := ConLecheX86.F2.Prove.F7.Step.head_self hwf hva hna
    intro m' hm'
    rw [slots64, e16, memRegion_cells (s.regs.rsp.toBitVec + 72#64) 1 (by lia), cells_succ _ 0, cells_zero,
      memRegion_cells (s.regs.rsp.toBitVec + 64#64) 1 (by lia), cells_succ _ 0, cells_zero,
      memRegion_cells (s.regs.rsp.toBitVec + 8#64 + 8#64) 6 (by lia), cells_succ _ 5,
      cells_succ _ 4, cells_succ _ 3, cells_succ _ 2, cells_succ _ 1, cells_succ _ 0, cells_zero] at hm'
    obtain ⟨hh, hh1, hh2⟩ := hm'
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨w, u, v2, v3, v4, v5, v6, v7, hh1⟩ := hh1
    dsimp only at hh1
    have hm' : SepProp.Satisfies _ m' := ⟨hh, hh1, hh2⟩
    refine exit_cut (C := cuts V K UW n x R ra t)
      (Cut.s (ConLecheX86.F2.Prove.F7.KArgs.next V x g.xi g.σ g.φ (⟨g.a, g.b, x.a.d⟩ : HHD)) g w u
        (.haDone [g.w0, g.w8, v2, v3, v4, v5, v6, v7] g.a)) rfl (M := fun m'' => m'' = m') ?_ m' rfl
    intro m'' e
    subst e
    refine ⟨⟨hctx, h13, ⟨⟨?_, hdf, hkept, h14, h15, h12, hS, hB, ?_, ?_, harea, hlim, Nat.le_trans hφx hφn,
      Nat.le_trans hφx hφt, hla, hlb⟩, rfl, hbx, hbp, hbx, hself, hla, hrep, hacc0⟩, hslw.2⟩, ?_, ?_⟩
    · show s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64
      rw [hsp']
    · show t.regs.rsp.toBitVec.toNat % 16 = 8
      lia
    · show x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat
      lia
    · show m'' ⊨ CutMemL V (ConLecheX86.F2.Prove.F7.KArgs.next V x g.xi g.σ g.φ (⟨g.a, g.b, x.a.d⟩ : HHD)) R ra t w u
        [g.w0, g.w8, v2, v3, v4, v5, v6, v7] g.xi g.φ
      simp only [CutMemL, FrameL, KCells, StoreCells2, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
      rw [hsp', ← hB']
      xsep hm'
    · show 2 ^ 36 * (3 * g.φ) + 1 + (2 ^ 33 + 1 + g.a) < 2 ^ 36 * (3 * g.φ + 1)
      lia
  ·
    have h5 := ‹BitVec.setWidth 8 (g.xi.img.us.getD _ 0#32) = 5#8›
    have h5' : BitVec.setWidth 8 (g.xi.img.us.getD g.a 0#32) = 5#8 := by
      first | (rw [hbx] at h5; exact h5) | exact h5
    have hia := ConLecheX86.F2.Prove.F7.Step.isApp_of_tag8 hrep.1.arena hla h5'
    intro m' hm'
    rw [slots64, e16, memRegion_cells (s.regs.rsp.toBitVec + 72#64) 1 (by lia), cells_succ _ 0, cells_zero,
      memRegion_cells (s.regs.rsp.toBitVec + 64#64) 1 (by lia), cells_succ _ 0, cells_zero,
      memRegion_cells (s.regs.rsp.toBitVec + 8#64 + 8#64) 6 (by lia), cells_succ _ 5,
      cells_succ _ 4, cells_succ _ 3, cells_succ _ 2, cells_succ _ 1, cells_succ _ 0, cells_zero] at hm'
    obtain ⟨hh, hh1, hh2⟩ := hm'
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨w, u, v2, v3, v4, v5, v6, v7, hh1⟩ := hh1
    dsimp only at hh1
    have hm' : SepProp.Satisfies _ m' := ⟨hh, hh1, hh2⟩
    refine exit_cut (C := cuts V K UW n x R ra t)
      (Cut.s (ConLecheX86.F2.Prove.F7.KArgs.next V x g.xi g.σ g.φ (⟨g.a, g.b, x.a.d⟩ : HHD)) g w u
        (.ha [g.w0, g.w8, v2, v3, v4, v5, v6, v7] g.a)) rfl (M := fun m'' => m'' = m') ?_ m' rfl
    intro m'' e
    subst e
    refine ⟨⟨hctx, h13, ⟨⟨?_, hdf, hkept, h14, h15, h12, hS, hB, ?_, ?_, harea, hlim, Nat.le_trans hφx hφn,
      Nat.le_trans hφx hφt, hla, hlb⟩, rfl, hbx, hbp, hbx, rfl, hla, hrep, hacc0, hia⟩, hslw.2⟩, ?_, ?_⟩
    · show s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64
      rw [hsp']
    · show t.regs.rsp.toBitVec.toNat % 16 = 8
      lia
    · show x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat
      lia
    · show m'' ⊨ CutMemL V (ConLecheX86.F2.Prove.F7.KArgs.next V x g.xi g.σ g.φ (⟨g.a, g.b, x.a.d⟩ : HHD)) R ra t w u
        [g.w0, g.w8, v2, v3, v4, v5, v6, v7] g.xi g.φ
      simp only [CutMemL, FrameL, KCells, StoreCells2, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
      rw [hsp', ← hB']
      xsep hm'
    · show 2 ^ 36 * (3 * g.φ) + 1 + (2 ^ 33 + 2 + g.a) < 2 ^ 36 * (3 * g.φ + 1)
      lia

end Exits

end ConLecheX86.F2.Prove.F7.Lazy
