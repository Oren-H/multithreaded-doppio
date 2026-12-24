import ConLecheX86.F2.Prove.F11.G4.P4BlockSpecX
import ConLecheX86.F2.Prove.F11.G4.Part144.CbcCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpec
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormX
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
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
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F11.Tbl.SpbCuts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.Cbc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.Cbc

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.F2.Prove.F11.G4.P4

/-- One word peeled from the top of the stack area. -/
theorem peel8m {lo x : BitVec 64} (h : lo.toNat + 8 ≤ x.toNat) :
    memRegion lo (x.toNat - lo.toNat) =
      memRegion (x - 8#64) 8 ∗ memRegion lo ((x - 8#64).toNat - lo.toNat) := by
  have hx := x.isLt
  rw [memRegion_split_below (n := 8) h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

/-- The `n` words below `r`, with the rest of the area innermost. -/
def FrameCellsM (lo : BitVec 64) : BitVec 64 → Nat → SepProp
  | r, 0 => memRegion lo (r.toNat - lo.toNat)
  | r, n + 1 => memRegion (r - 8#64) 8 ∗ FrameCellsM lo (r - 8#64) n

theorem frameCellsM_eq (lo : BitVec 64) : ∀ (r : BitVec 64) (n : Nat), lo.toNat + 8 * n ≤ r.toNat →
    memRegion lo (r.toNat - lo.toNat) = FrameCellsM lo r n
  | _, 0, _ => rfl
  | r, n + 1, h => by
    have hx := r.isLt
    have h8 : (r - 8#64).toNat = r.toNat - 8 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    rw [peel8m (by lia), frameCellsM_eq lo (r - 8#64) n (by lia)]
    rfl

/-- **The frame of this function**: the thirteen frame words and the four saved registers, from `r` up, are
the area's bytes below `r + 136`. -/
theorem frame17m {lo r : BitVec 64} (hlo : lo.toNat ≤ r.toNat) (hr : r.toNat + 136 < 2 ^ 64) :
    memRegion lo ((r + 136#64).toNat - lo.toNat) =
      memRegion (r + 128#64) 8 ∗ (memRegion (r + 120#64) 8 ∗ (memRegion (r + 112#64) 8 ∗
      (memRegion (r + 104#64) 8 ∗ (memRegion (r + 96#64) 8 ∗ (memRegion (r + 88#64) 8 ∗
      (memRegion (r + 80#64) 8 ∗ (memRegion (r + 72#64) 8 ∗ (memRegion (r + 64#64) 8 ∗
      (memRegion (r + 56#64) 8 ∗ (memRegion (r + 48#64) 8 ∗ (memRegion (r + 40#64) 8 ∗
      (memRegion (r + 32#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 16#64) 8 ∗
      (memRegion (r + 8#64) 8 ∗ (memRegion r 8 ∗
        memRegion lo (r.toNat - lo.toNat))))))))))))))))) := by
  have hadd : (r + 136#64).toNat = r.toNat + 136 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia
  rw [frameCellsM_eq lo (r + 136#64) 17 (by lia)]
  have step : ∀ m n : Nat, m + 8 = n → n ≤ 136 → r + BitVec.ofNat 64 n - 8#64 = r + BitVec.ofNat 64 m := by
    intro m n hmn hn
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have a1 : r + 136#64 - 8#64 = r + 128#64 := step 128 136 rfl (by lia)
  have a2 : r + 128#64 - 8#64 = r + 120#64 := step 120 128 rfl (by lia)
  have a3 : r + 120#64 - 8#64 = r + 112#64 := step 112 120 rfl (by lia)
  have a4 : r + 112#64 - 8#64 = r + 104#64 := step 104 112 rfl (by lia)
  have a5 : r + 104#64 - 8#64 = r + 96#64 := step 96 104 rfl (by lia)
  have a6 : r + 96#64 - 8#64 = r + 88#64 := step 88 96 rfl (by lia)
  have a7 : r + 88#64 - 8#64 = r + 80#64 := step 80 88 rfl (by lia)
  have a8 : r + 80#64 - 8#64 = r + 72#64 := step 72 80 rfl (by lia)
  have a9 : r + 72#64 - 8#64 = r + 64#64 := step 64 72 rfl (by lia)
  have a10 : r + 64#64 - 8#64 = r + 56#64 := step 56 64 rfl (by lia)
  have a11 : r + 56#64 - 8#64 = r + 48#64 := step 48 56 rfl (by lia)
  have a12 : r + 48#64 - 8#64 = r + 40#64 := step 40 48 rfl (by lia)
  have a13 : r + 40#64 - 8#64 = r + 32#64 := step 32 40 rfl (by lia)
  have a14 : r + 32#64 - 8#64 = r + 24#64 := step 24 32 rfl (by lia)
  have a15 : r + 24#64 - 8#64 = r + 16#64 := step 16 24 rfl (by lia)
  have a16 : r + 16#64 - 8#64 = r + 8#64 := step 8 16 rfl (by lia)
  have a17 : r + 8#64 - 8#64 = r := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  simp only [FrameCellsM, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17]

/-- The four saved registers, weakened to the area's bytes (`SavedW` unfolded, as the region's memory has
it after the reads). -/
theorem savedW_regions (r v0 v1 v2 v3 : BitVec 64) :
    (((r + 104#64) ↦₆₄ v0) ∗ (((r + 112#64) ↦₆₄ v1) ∗ (((r + 120#64) ↦₆₄ v2) ∗
        ((r + 128#64) ↦₆₄ v3)))) ⊢
      memRegion (r + 104#64) 8 ∗ (memRegion (r + 112#64) 8 ∗
      (memRegion (r + 120#64) 8 ∗ memRegion (r + 128#64) 8)) :=
  sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)))

/-- The thirteen frame words, weakened to the area's bytes (the five FVMAP words one by one); `FrameW`
unfolded at `some O`, as the region's memory has it after the reads. -/
theorem frameW_regions (r v0 v1 v2 v3 v4 v5 : BitVec 64) (ws : List (BitVec 64)) (v6 : BitVec 64)
    (w0 w1 w2 w3 w4 : BitVec 64) (hws : ws = [w0, w1, w2, w3, w4])
    (h56 : r + 48#64 + 8#64 = r + 56#64) (h64 : r + 56#64 + 8#64 = r + 64#64)
    (h72 : r + 64#64 + 8#64 = r + 72#64) (h80 : r + 72#64 + 8#64 = r + 80#64) :
    ((r ↦₆₄ v0) ∗ (((r + 8#64) ↦₆₄ v1) ∗ (((r + 16#64) ↦₆₄ v2) ∗ (((r + 24#64) ↦₆₄ v3) ∗
      (((r + 32#64) ↦₆₄ v4) ∗ (((r + 40#64) ↦₆₄ v5) ∗ (((r + 48#64) ↦₆₄* ws) ∗
        (((r + 88#64) ↦₆₄ v6) ∗ memRegion (r + 96#64) 8)))))))) ⊢
      memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗ (memRegion (r + 16#64) 8 ∗
      (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗ (memRegion (r + 40#64) 8 ∗
      ((memRegion (r + 48#64) 8 ∗ (memRegion (r + 56#64) 8 ∗ (memRegion (r + 64#64) 8 ∗
        (memRegion (r + 72#64) 8 ∗ memRegion (r + 80#64) 8)))) ∗
      (memRegion (r + 88#64) 8 ∗ memRegion (r + 96#64) 8))))))) := by
  subst hws
  rw [pointsToWords64_cons, h56, pointsToWords64_cons, h64, pointsToWords64_cons, h72,
    pointsToWords64_cons, h80, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  refine sepConj_mono (pointsTo64_memRegion _ _) ?h1
  refine sepConj_mono (pointsTo64_memRegion _ _) ?h2
  refine sepConj_mono (pointsTo64_memRegion _ _) ?h3
  refine sepConj_mono (pointsTo64_memRegion _ _) ?h4
  refine sepConj_mono (pointsTo64_memRegion _ _) ?h5
  refine sepConj_mono (pointsTo64_memRegion _ _) ?h6
  refine sepConj_mono ?blk ?tail
  · refine sepConj_mono (pointsTo64_memRegion _ _) ?b1
    refine sepConj_mono (pointsTo64_memRegion _ _) ?b2
    refine sepConj_mono (pointsTo64_memRegion _ _) ?b3
    exact sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)
  · exact sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _)

/-- A cons of the motive positions: position 0 when the head is a motive, then the tail's shifted by one. -/
theorem motPosOf_cons' (x : ClassSlot) (sls : List ClassSlot) :
    Dread.motPosOf (x :: sls) =
      (match x with | .motive _ => [0] | _ => []) ++ (Dread.motPosOf sls).map (· + 1) := by
  unfold Dread.motPosOf
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
  have hmap : ∀ (f : Nat → Bool), ((List.range sls.length).map (· + 1)).filter f =
      ((List.range sls.length).filter (fun s => f (s + 1))).map (· + 1) := by
    intro f
    rw [List.filter_map]
    rfl
  cases x with
  | motive k =>
    simp only [List.getElem?_cons_zero]
    rw [hmap]
    simp only [List.cons_append, List.nil_append]
    congr 1
  | minor c cn ihs =>
    simp only [List.getElem?_cons_zero]
    rw [hmap]
    simp only [List.nil_append]
    congr 1

/-- A cons of the classes: the head's key when it is a motive, then the tail's. -/
theorem classes_cons' (x : ClassSlot) (sls : List ClassSlot) :
    ClassRead.classes (x :: sls) =
      (match x with | .motive k => [k] | _ => []) ++ ClassRead.classes sls := by
  cases x <;> rfl

/-- **The motive positions and the classes have the same count.** -/
theorem motPos_length_eq' : ∀ (sls : List ClassSlot),
    (Dread.motPosOf sls).length = (ClassRead.classes sls).length
  | [] => rfl
  | x :: sls => by
    have ih : (Dread.motPosOf sls).length = (ClassRead.classes sls).length := motPos_length_eq' sls
    rw [motPosOf_cons', classes_cons']
    cases x <;> simp [ih]

variable (T : TierI) [XHost]

omit [XHost] in
theorem made_outE (a : IArgs T CbA) (E : ConLecheX86.Prove.Env.EnvImg) (g : MGh T) (s' : MachineData)
    (hrax : s'.regs.rax.toBitVec = g.RD) (hrdx : s'.regs.rdx.toBitVec = g.O)
    (hRD : g.RD = a.rt) (h1 : g.RD.toNat + 32 ≤ g.q1.toNat) (h2 : g.q1.toNat ≤ g.K.toNat)
    (h3 : g.K.toNat + 24 * g.keys.length ≤ g.q2.toNat) (h4 : g.q2.toNat ≤ g.O.toNat)
    (hko : KeysOK g.keys g.kw) (hsh : KeyShape g.keys (ClassRead.classes g.rd.slots))
    (htms : g.tms.length = g.keys.length) (hms : g.ms.length = g.keys.length)
    (hOrt : g.O.toNat + 64 * g.keys.length ≤ g.rt.toNat) :
    (ReadMadeAt g.RD g.SA g.M g.RC g.q1 g.rd ∗ (((g.RD + 24#64) ↦₆₄ g.O) ∗
      (memRegion g.q1 (g.K.toNat - g.q1.toNat) ∗ ((g.K ↦₆₄* g.kw) ∗
        (keySegs g.kw g.keys (g.K + BitVec.ofNat 64 (24 * g.keys.length)) g.q2 ∗
          (memRegion g.q2 (g.O.toNat - g.q2.toNat) ∗
            (X86WP.Heap.pointsToWords64 g.O g.tms.flatten ∗
              majSegs (a.a.mj E g.K g.keys g.kw g.O) g.ms g.tms
                (g.O + BitVec.ofNat 64 (64 * g.keys.length)) g.rt)))))))
      ⊢ cbcOutE E a.a (g.rd, g.ms) s' a.rt g.rt := by
  obtain ⟨hind, hlvls, hdsl⟩ := hsh
  refine Entails.sepExists_right g.RD (Entails.sepExists_right g.q1 (Entails.sepExists_right g.K
    (Entails.sepExists_right g.q2 (Entails.sepExists_right g.O (Entails.sepExists_right g.keys
      (Entails.sepExists_right g.kw (Entails.sepExists_right g.tms ?_)))))))
  refine entails_trans ?_ (pure_intro ⟨hrax, hrdx, by rw [hRD]; lia, h1, h2, h3, h4, hind, hlvls,
    hdsl, hko, htms, hms, hOrt⟩)
  rw [show g.RD.toNat - a.rt.toNat = 0 by rw [hRD]; lia, memRegion_zero, emp_sepConj]
  exact sepConj_mono_left (readMadeAt_readOut _ _ _ _ _ _)

set_option maxHeartbeats 4000000 in
theorem r_member_gen {k : Nat} (hk : XInfixAt code k) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat)
    (a : IArgs T CbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : MGh T)
    (P : Cut T → MachineData → Prop)
    (hdown : ∀ s, P (.member g) s → (cuts T L nd a R ra t).pre (.member g) s)
    (Ex : Prop) (hdownE : ∀ s, P (.member g) s → Ex)
    (hup_count : Ex → ∀ s, (cuts T L nd a R ra t).pre (.count g) s → P (.count g) s)
    (c : Contract (IArgs T CbA))
    (OUT : CbA → ClassRead × List TargetMajor → MachineData → BitVec 64 → BitVec 64 → KImg T.V → SepProp)
    (hout : Ex → ∀ s' : MachineData,
      P4.cbcOutE g.E a.a (g.rd, g.ms) s' a.rt g.rt ⊢ OUT a.a (g.rd, g.ms) s' a.rt g.rt g.x)
    (hret : ∀ (v : ClassRead × List TargetMajor) (σ' : RState) (x' : KImg T.V) (φ' : Nat)
      (rt' : BitVec 64) {st : MachineData},
      st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → st.df = false →
      Kraken.X64.SysV.SavedRegs t st → Kept t st →
      (@checkBlockClassesF2 RState T.I a.a.mode a.fe a.a.p a.a.params a.σ = .ok (v, σ') ∧
        (cbcSig (nd + 96)).res v σ' st.noMem ∧
        KRep T.V ((cbcSig (nd + 96)).view a.a a.fe v) x' σ' ∧ IGeom T a.x x' ∧
        KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ a.rt.toNat ≤ rt'.toNat ∧
        IbRoomOK a.rb rt' a.rl) →
      (st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
        ((KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗
          (cbcSig (nd + 96)).xcells a.a ∗ OUT a.a v st.noMem a.rt rt' x' ∗
          memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)) →
      c.Outcome 0 a R ra t ⟨st, ra⟩) :
    ({ cuts T L nd a R ra t with pre := P }).Region (c.Outcome 0 a R ra t) (.member g) := by
  xenter hk
  have hEx : Ex := hdownE _ hpre
  replace hpre := hdown _ hpre
  obtain ⟨⟨hbase, hmaj, hmsl, htmsl, htmok, hkl, hcls, hpk, htk, hbelow, hrbx, hrbp, hOle, hOend,
    hRDrt, hRDq1, hq1K, hKq2, hq2O, hkeysok, hshape, hres⟩, hi0, hcnt0⟩ := hpre
  obtain ⟨htsp, h14e, h15e, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, hka, hext,
    hφ, hext_pk, hrt, hroom⟩ := hbase
  obtain ⟨⟨-, -, -, -, -, hlim, hneed, -⟩, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0, htsp] at hneed harea
  have hrl : g.rt.toNat ≤ a.rl.toNat := hroom.le2
  have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
  have hspLt := s.regs.rsp.toBitVec.isLt
  have htspN : (s.regs.rsp.toBitVec + 136#64).toNat = (s.regs.rsp.toBitVec.toNat + 136) % 2 ^ 64 := by
    rw [BitVec.toNat_add]; rfl
  have hneedN : a.lo.toNat + (cbcSig (nd + 96)).need ≤ (s.regs.rsp.toBitVec + 136#64).toNat := hneed
  rw [show (cbcSig (nd + 96)).need = nd + 96 + 144 from rfl, htspN] at hneedN
  have hlo : a.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := by lia
  have h136 : a.lo.toNat + 136 ≤ (s.regs.rsp.toBitVec + 136#64).toNat := by rw [htspN]; lia
  have hts : s.regs.rsp.toBitVec + 136#64 - 136#64 = s.regs.rsp.toBitVec := BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 136) h136
  rw [hts] at hsr hsw
  have hRDN : g.RD.toNat = a.rt.toNat := by rw [hRDrt]
  have hwrRD : WrOK (g.RD + 24#64) 8 := by
    refine hwr.within ?_
    have hsub : (g.RD + 24#64 - a.rt).toNat = 24 := by
      rw [hRDrt]
      have : a.rt + 24#64 - a.rt = 24#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        have := a.rt.isLt
        lia
      rw [this]
      rfl
    rw [hsub]
    lia
  xrun hk
  case h.hf =>
    rename_i hult
    have hlt2 : s.regs.rbp.toBitVec.toNat < s.regs.rbx.toBitVec.toNat := by
      simpa [BitVec.ult] using hult
    have hlt : g.t < a.a.p.k := by lia
    have hrd40 : RdOK (s.regs.rsp.toBitVec + 40#64) 8 := hsr.sub 40 8 (by lia)
    have hrd24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := hsr.sub 24 8 (by lia)
    have hrdNC : RdOK (g.RD + 4#64) 4 := by
      refine RdOK.within_wr hwr ?_
      have h4 : a.rt + 4#64 - a.rt = 4#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        have := a.rt.isLt
        lia
      have hsub : (g.RD + 4#64 - a.rt).toNat = 4 := by rw [hRDrt, h4]; rfl
      rw [hsub]
      lia
    simp only [CMem, MMade, ReadMadeAt, Dread.RdCells, FrameW]
    xrun hk
    have hmot : (Dread.motPosOf g.rd.slots).length = nCls g.rd := motPos_length_eq' g.rd.slots
    have hmsN : g.ms.length = nCls g.rd := by rw [hmsl, hkl]
    xcut (.count g)
    · refine hup_count hEx _ ?_
      dsimp only [cuts]
      refine ⟨⟨⟨htsp, h14e, h15e, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, hka,
        hext, hφ, hext_pk, hrt, hroom⟩, hmaj, hmsl, htmsl, htmok, hkl, hcls, hpk, htk, hbelow, hrbx, hrbp,
        hOle, hOend, hRDrt, hRDq1, hq1K, hKq2, hq2O, hkeysok, hshape, hres⟩, hlt, by lia,
      ?_, ?_, ?_, ?_⟩
      · show g.cnt = CbcM.countMem (List.take g.i g.ms) g.t
        rw [hi0, hcnt0, List.take_zero]
        rfl
      · show g.O = g.O + BitVec.ofNat 64 (64 * g.i)
        rw [hi0]
        simp
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 (Dread.motPosOf g.rd.slots).length)).toNat
          = g.ms.length - g.i
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hmot, hi0]
        rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
        lia
      · show (0#64).toNat = g.cnt
        rw [hcnt0]
        rfl
    · exact hm
    · show (a.a.p.k - g.t) * BIG + (g.ms.length - g.i) < (a.a.p.k - g.t) * BIG + (BIG - 1)
      rw [show BIG = 8589934600 from rfl]
      lia
  case ht =>
    rename_i hult
    have hnlt : ¬ (s.regs.rbp.toBitVec.toNat < s.regs.rbx.toBitVec.toNat) := by
      simpa [BitVec.ult] using hult
    have hteq : g.t = a.a.p.k := by lia
    have hrd24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := hsr.sub 24 8 (by lia)
    have hrd40 : RdOK (s.regs.rsp.toBitVec + 40#64) 8 := hsr.sub 40 8 (by lia)
    have hrd104 : RdOK (s.regs.rsp.toBitVec + 104#64) 8 := hsr.sub 104 8 (by lia)
    have hrd112 : RdOK (s.regs.rsp.toBitVec + 112#64) 8 := hsr.sub 112 8 (by lia)
    have hrd120 : RdOK (s.regs.rsp.toBitVec + 120#64) 8 := hsr.sub 120 8 (by lia)
    have hrd128 : RdOK (s.regs.rsp.toBitVec + 128#64) 8 := hsr.sub 128 8 (by lia)
    have hrd136 : RdOK (s.regs.rsp.toBitVec + 136#64) 8 := hsr.sub 136 8 (by lia)
    simp only [CMem, MMade, FrameW, SavedW]
    xrun hk
    xend
    refine hret (g.rd, g.ms) g.σ g.x g.φ g.rt ?_ hdf ?hsaved hkept
      ⟨ran_ok T hmaj (by rw [← hteq]; exact hbelow), hres, hrep, hgeo, hka, hext, hφ, hext_pk, hrt,
        hroom⟩ ?_
    case hsaved => exact ⟨rfl, rfl, rfl, rfl, h14e, h15e⟩
    · show s.regs.rsp.toBitVec + 144#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    ·
      have e56 : s.regs.rsp.toBitVec + 48#64 + 8#64 = s.regs.rsp.toBitVec + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e64 : s.regs.rsp.toBitVec + 56#64 + 8#64 = s.regs.rsp.toBitVec + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e72 : s.regs.rsp.toBitVec + 64#64 + 8#64 = s.regs.rsp.toBitVec + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e80 : s.regs.rsp.toBitVec + 72#64 + 8#64 = s.regs.rsp.toBitVec + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have hm1 := Satisfies.mono (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (savedW_regions _ _ _ _ _) (sepConj_mono_left
          (frameW_regions _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl e56 e64 e72 e80))))) hm
      rw [htsp, frame17m (lo := a.lo) (r := s.regs.rsp.toBitVec) hlo (by lia)]
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (SepProp.entails_trans
            (made_outE T a g.E g _ rfl rfl hRDrt hRDq1 hq1K hKq2 hq2O hkeysok hshape htmsl
              hmsl (by rw [← hmsl]; exact hOend)) (hout hEx _))))))))) ?_
      xsep hm1

end ConLecheX86.F2.Prove.F11.G4.Part144.Cbc
