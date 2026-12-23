import ConLecheX86.F2.Prove.F11.Iota.ListAnnEq
import ConLecheX86.F2.Prove.F11.Iota.PartsRelForms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.ListEqForms
import ConLecheX86.F2.Prove.F11.Iota.ListEqModel
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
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
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11.Iota.ListLvlEq (flag flag_of_eq flag_of_eq' flag_of_ne flag_toNat min_of_ule min_of_ult rsp40_al sub40_add32 sub40_add24 sub40_add16 sub40_add8 meas_lt rsp_sub40 rsp_48 succ_toNat ult_true ult_false sub8_toNat sub_8_8 sub_16_8 sub_24_8 sub_32_8 add40_sub8 add40_sub16 add40_sub24 add40_sub32 add40_sub40 add48_eq sub40_add40 toNat_sub_k split8 split40)

namespace ConLecheX86.F2.Prove.F11.Iota.ListAnnEqR
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

variable [XHost] (T : TierI) (nd : Nat)

inductive Cut (T : TierI)
  | entry
  | loop (i : Nat) (σ : RState) (xc : KImg T.V) (φ : Nat)

/-- What the loop head holds (`rsp` = the entry's `rsp - 40`). -/
def Base (x : IArgs T LL) (t s : MachineData) (i : Nat) (σc : RState) (xc : KImg T.V) (φc : Nat) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.lo.toNat + (48 + (32 + nd)) ≤ t.regs.rsp.toBitVec.toNat ∧ x.φ ≤ fuelTop ∧
  KAcc T.V x.S x.B x.x ∧ IbRoomAcc x.S x.rt x.rl ∧
  (RdOK (BitVec.ofNat 64 x.a.pa) (4 * x.a.as.length) ∧ RdOK x.a.base (8 * x.a.ws.length)) ∧
  StackArea x.lo t.regs.rsp.toBitVec ∧ IbRoomOK x.rb x.rt x.rl ∧
  (x.a.as.length < 2 ^ 32 ∧ ∀ h ∈ x.a.as, h < 2 ^ 32) ∧ SegList x.a.base x.a.ws x.a.pb x.a.bs ∧
  x.a.base.toNat % 8 = 0 ∧ 8 * x.a.ws.length ≤ 2 ^ 64 ∧
  (∀ h ∈ x.a.as, LiveE σc.store h) ∧ (∀ h ∈ x.a.bs, LiveE σc.store h) ∧
  s.regs.rbx.toBitVec.toNat = x.a.pa ∧ s.regs.rbp.toBitVec.toNat = x.a.pb ∧
  s.regs.r12.toBitVec.toNat = min x.a.as.length x.a.bs.length ∧ s.regs.r13.toBitVec.toNat = i ∧
  i ≤ min x.a.as.length x.a.bs.length ∧
  KRep T.V x.fe xc σc ∧ KGeom T.V x.x xc ∧ x.σ.store.Ext σc.store ∧ φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img ∧
  (@listAnnEqF2 RState T.I x.fe x.a.as x.a.bs) x.σ = (@listAnnEqF2 RState T.I x.fe (x.a.as.drop i) (x.a.bs.drop i)) σc

/-- The memory at the loop head. -/
def LoopMem (x : IArgs T LL) (R : SepProp) (ra : Int64) (t s : MachineData) (xc : KImg T.V) (φc : Nat) :
    SepProp :=
  ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ flag x.a) ∗
    ((KCells T.V x.S x.B xc ∗ KnotWords x.S x.lim φc false ∗ IbRoom x.S x.rb x.rt x.rl ∗
      (IbList (BitVec.ofNat 64 x.a.pa) (G0.cells32 x.a.as) ∗ (x.a.base ↦₆₄* x.a.ws)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)

def cuts2 (x : IArgs T LL) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_list_ann_eq" | .loop .. => "ib_list_ann_eq__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (listAnnEqCR T (32 + nd)).args x s ∧ (listAnnEqCR T (32 + nd)).acc x s
    | .loop i σc xc φc => fun s => Base T nd x t s i σc xc φc
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗ IbRoom x.S x.rb x.rt x.rl ∗
          ((IbList (BitVec.ofNat 64 x.a.pa) (G0.cells32 x.a.as) ∗ (x.a.base ↦₆₄* x.a.ws)) ∗ emp) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .loop _ _ xc φc => fun s => SepProp.Satisfies (LoopMem T x R ra t s xc φc)
  meas
    | .entry => fun _ => 2 ^ 66
    | .loop .. => fun s => s.regs.r12.toBitVec.toNat - s.regs.r13.toBitVec.toNat

/-- **The return** from the loop's frame at `r` (the entry's `rsp - 40`): `addq $8, %rsp`, four pops, `retq`,
with the answer `v` in `rax` and the model's run. -/
theorem ll_ret {x : IArgs T LL} {R : SepProp} {ra : Int64} {t st : MachineData} (r : BitVec 64)
    (v : Bool) (σ' : RState) (x' : KImg T.V) (φ' : Nat)
    (hr : t.regs.rsp.toBitVec = r + 40#64) (hrsp : st.regs.rsp.toBitVec = r + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hlo : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat)
    (hM : (@listAnnEqF2 RState T.I x.fe x.a.as x.a.bs) x.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep T.V x.fe x' σ') (hgeo : KGeom T.V x.x x') (hacc : KAcc T.V x.S x.B x.x)
    (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img) (hroom : IbRoomOK x.rb x.rt x.rl)
    {w1 w2 w3 w4 w5 : BitVec 64}
    (hm : st.dmem ⊨ ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ w1) ∗ ((r + 24#64) ↦₆₄ w2) ∗
        ((r + 16#64) ↦₆₄ w3) ∗ ((r + 8#64) ↦₆₄ w4) ∗ (r ↦₆₄ w5) ∗
        ((KCells T.V x.S x.B x' ∗ KnotWords x.S x.lim φ' false ∗ IbRoom x.S x.rb x.rt x.rl ∗
          (IbList (BitVec.ofNat 64 x.a.pa) (G0.cells32 x.a.as) ∗ (x.a.base ↦₆₄* x.a.ws)) ∗ memRegion x.lo (r.toNat - x.lo.toNat)) ∗ R)) :
    (listAnnEqCR T (32 + nd)).Outcome 0 x R ra t ⟨st, ra⟩ := by
  have hrsp' : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 := by rw [hrsp, hr, add48_eq]
  refine ConLecheX86.F2.Prove.F11.ibKW.out_ret T v σ' x' φ' x.rt hrsp' hdf hsaved hkept
    ⟨⟨hM, hrax, hrep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo, hacc.of_geom hgeo, hext, hφ, hext_pk, Nat.le_refl _, hroom⟩, hgeo.2.2.1⟩ ?_
  rw [split40 hlo, hr, add40_sub8, add40_sub16, add40_sub24, add40_sub32, add40_sub40]
  have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))) hm
  simp only [sigLLR, pure_true, emp_sepConj]
  xsep hm'

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ListAnnEq.code k) (x : IArgs T LL) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts2 T nd x R ra t).Region ((listAnnEqCR T (32 + nd)).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, ⟨⟨hdi, hsi, hdx, hcx, hsa, hsb, hla, hlb⟩, hb8, hw8⟩, hrep,
    hφt, hlim, hneed, hroom⟩, -⟩, ⟨hacc, hracc, hxacc, harea⟩⟩ := hpre
  have h48 : x.lo.toNat + (48 + (32 + nd)) ≤ s.regs.rsp.toBitVec.toNat := hneed
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
  rw [split40 (show x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat by omega)]
  xrun hk
  all_goals
    rename_i heq hlt _
    xcut (Cut.loop 0 x.σ x.x x.φ)
    case pre =>
      refine ⟨?_, rsp40_al hal (by omega), hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, h14, h15, hlim,
        by rw [← hsp]; exact h48, hφt, hacc, hracc, hxacc, by rw [← hsp]; exact harea, hroom, hsa, hsb, hb8, hw8,
        hla, hlb, hdi, hdx, ?_, rfl, Nat.zero_le _, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, rfl⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
        rw [sub40_add40, hsp]
      · first
          | exact min_of_ule hsi hcx hlt
          | exact min_of_ult hsi hcx hlt
    case mem =>
      rw [hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1] at hm
      simp only [LoopMem]
      rw [sub40_add40, sub40_add32, sub40_add24, sub40_add16, sub40_add8]
      first
        | rw [flag_of_eq hsi hcx heq]
        | rw [flag_of_eq' hsi hcx heq]
        | rw [flag_of_ne hsi hcx heq]
      xsep hm
    case meas => exact meas_lt _

/-- The ghost of the call of `ib_ann_eq` at the pair `(a, b)`. -/
abbrev ghost (x : IArgs T LL) (xc : KImg T.V) (σc : RState) (φc : Nat) (a b : Handle) :
    KArgs T.V ConLecheX86.Prove.F11.Iota.AE :=
  ⟨x.S, x.B, x.fe, xc, σc, φc, false, x.lo, x.lim, ⟨a, b, coreWalkFuel⟩⟩

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt ListAnnEq.code k)
    (hae : (@annEqC _ T.V T.I nd fuelTop).Meets 0 (Kraken.Labels.label! "ib_ann_eq")) (x : IArgs T LL) (R : SepProp)
    (ra : Int64) (t : MachineData) (i : Nat) (σc : RState) (xc : KImg T.V) (φc : Nat) :
    (cuts2 T nd x R ra t).Region ((listAnnEqCR T (32 + nd)).Outcome 0 x R ra t) (.loop i σc xc φc) := by
  xenter hk
  obtain ⟨hsp, hal, h14', h15', hdf, hkept, hS, hB, hlim, hge, hφt, hacc, hracc, hxacc, harea, hroom,
    hsa, hsb, hb8, hw8, hla, hlb, hbx, hbp, hmin, hi, him, hrep, hgeo, hext, hφ, hext_pk, hM⟩ := hpre
  have hs40 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := rsp_sub40 hsp (by omega)
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
  rw [hsp, add40_sub40] at hsr hsw
  simp only [LoopMem]
  xstep 2
  xstep 1
  ·
    rename_i hg
    have hle := ult_false hi hg
    have hie : i = min x.a.as.length x.a.bs.length := by omega
    xrun hk
    xend
    exact ll_ret T nd s.regs.rsp.toBitVec (decide (x.a.as.length = x.a.bs.length)) σc xc φc hsp rfl
      (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14', h15'⟩ hkept (by omega)
      (hM.trans (ConLecheX86.F2.Prove.F11.Iota.ListEq.ann_end x.fe hie σc)) (flag_toNat x.a) hrep hgeo hacc hext hφ hext_pk hroom (by xsep hm)
  ·
    rename_i hg
    have hlt := ult_true hi hg
    have ha : i < x.a.as.length := by omega
    have hb : i < x.a.bs.length := by omega
    have hoffA := cell_off hbx hi (Nat.lt_trans ha hsa.1)
    have hoffB := seg_off hsb hw8 hb hbp hi
    have halA : 4 * i % 4 = 0 := by omega
    have halB := seg_al hsb hb8 hb
    have hinA : 4 * i / 4 < (G0.cells32 x.a.as).length := by
      simp only [G0.cells32, List.length_map]; omega
    have hinB := seg_in hsb hb
    obtain ⟨hbaB, hal4B, hendB⟩ := hsb.1 (List.ne_nil_of_length_pos (by omega))
    have hrdA : RdOK (s.regs.rbx.toBitVec + s.regs.r13.toBitVec * 4#64) 4 :=
      RdOK.within hxacc.1 (by rw [hoffA]; omega)
    have hrdB : RdOK (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) 4 :=
      RdOK.within hxacc.2 (by rw [hoffB]; omega)
    have hacc' : KAcc T.V x.S x.B xc := hacc.of_geom hgeo
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 48) (by omega)
      rwa [rsp_48 hsp] at this
    xrun hk
    xcallK hae with (ghost T x xc σc φc x.a.as[i] x.a.bs[i]) (frame := F1)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, FuelCell, TowerCell, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, emp_sepConj]
      xent
    case h14 => exact hS
    case h15 => exact hB
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hacc => exact hacc'
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' h14' h15' hkept ?_))
      repeat (first | exact hm' | replace hm' := any_absorb hm')
    case hregs =>
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hoffA, hoffB]
      exact ⟨cells_val ha hsa.2, seg_val hsb hb8 hb, hla _ (List.getElem_mem ha), hlb _ (List.getElem_mem hb),
        Nat.lt_of_lt_of_le (seg_lt hsb hb) (show 2 ^ 32 ≤ 3 * 4000000000 by decide)⟩
    case hneed =>
      show _ ≤ _
      simp only [sigAE]
      omega
    case hret =>
      intro s1 r σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
      have hG1 : KGeom T.V x.x x1 := hgeo.trans hgeo1
      have hX1 : x.σ.store.Ext σ1.store := hext.trans hext1
      have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
      have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφ
      have hrax : s1.regs.rax.toBitVec.toNat = r.toNat := hres1
      xrun hk
      ·
        rename_i hz
        have hv : r = true := resB_true hrax hz
        subst hv
        have h13' := succ_toNat hi (by omega : i < s.regs.r12.toBitVec.toNat)
        xcut (Cut.loop (i + 1) σ1 x1 φ1)
        case pre =>
          exact ⟨hsp, hal, h14', h15', rfl, hkept, hS, hB, hlim, hge, hφt, hacc, hracc, hxacc, harea, hroom,
            hsa, hsb, hb8, hw8, fun h hh => LiveE.ext hext1 (hla h hh), fun h hh => LiveE.ext hext1 (hlb h hh),
            hbx, hbp, hmin, h13', by omega, hrep1, hG1, hX1, hΦ1, hX1_pk,
            hM.trans (by rw [ConLecheX86.F2.Prove.F11.Iota.ListEq.ann_step x.fe ha hb]; exact cont_true hm1)⟩
        case mem =>
          simp only [LoopMem, KnotWords, LimitCell, FuelCell, TowerCell]
          xsep hm
        case meas => omega
      ·
        rename_i hz
        have hv : r = false := resB_false hrax hz
        subst hv
        xend
        exact ll_ret T nd s.regs.rsp.toBitVec false σ1 x1 φ1 hsp rfl (by first | rfl | exact hdf)
          ⟨rfl, rfl, rfl, rfl, h14', h15'⟩ hkept (by omega)
          (hM.trans (by rw [ConLecheX86.F2.Prove.F11.Iota.ListEq.ann_step x.fe ha hb]; exact cont_false hm1)) hrax hrep1 hG1 hacc hX1 hΦ1 hX1_pk hroom
          (by simp only [KnotWords, LimitCell, FuelCell, TowerCell]; xsep hm)

theorem ll_meets_code {k : Nat} (hk : XInfixAt ListAnnEq.code k)
    (hae : (@annEqC _ T.V T.I nd fuelTop).Meets 0 (Kraken.Labels.label! "ib_ann_eq")) :
    (listAnnEqCR T (32 + nd)).Meets 0 (Kraken.Labels.label! "ib_list_ann_eq") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  refine (cuts2 T nd x R ra t).runs_label
    (fun | .entry => r_entry T nd hk x R ra t | .loop i σc xc φc => r_loop T nd hk hae x R ra t i σc xc φc)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ ?_
  simp only [cuts2]
  simp only [listAnnEqCR, ibKW, ibWC, ibC, sigLLR, memRegion_zero, emp_sepConj] at hmem
  xsep hmem

theorem ib_list_ann_eq_meetsR {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_iota_parts_rel k)
    (hae : (@annEqC _ T.V T.I nd fuelTop).Meets 0 (Kraken.Labels.label! "ib_ann_eq")) :
    (listAnnEqCR T (32 + nd)).Meets 0 (Kraken.Labels.label! "ib_list_ann_eq") :=
  ll_meets_code T nd (XInfixAt.append_right (ConLecheX86.F2.Prove.F11.Iota.ListAnnEq.code_eq_text ▸ hk)) hae

end ConLecheX86.F2.Prove.F11.Iota.ListAnnEqR
