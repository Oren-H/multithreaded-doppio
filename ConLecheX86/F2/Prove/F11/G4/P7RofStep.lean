import ConLecheX86.F2.Prove.F11.G4.P7RulesOfWIP
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.IdxSorts
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P7Code
import ConLecheX86.F2.Prove.F11.G4.P7RcModel
import ConLecheX86.F2.Prove.F11.G4.P7RoLemmas
import ConLecheX86.F2.Prove.F11.G4.P7RuleCheck
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4
open_if_ns ConLecheX86.Prove.F11.G4.P7
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P7

namespace ConLecheX86.F2.Prove.F11.G4.P7.RulesOf
open_if_ns ConLecheX86.Prove.F11.G4.P7.RulesOf
open_if_ns ConLecheX86.Prove

/-- `movl %eax, %edx`: the zero-extended low half of a register holding a u32 handle. -/
theorem zext32_toNat {r : BitVec 64} {h : Nat} (hr : r.toNat = h) (h32 : h < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = h := by
  have hr32 : r.toNat < 2 ^ 32 := hr ▸ h32
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hr32,
    Nat.mod_eq_of_lt (Nat.lt_trans hr32 (by decide)), hr]

/-- A count below `2^32` stored as a word reads back as itself. -/
theorem ofNat64_toNat {n : Nat} (h32 : n < 2 ^ 32) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans h32 (by decide))

theorem ofNat64_succ_mul (k j : Nat) :
    BitVec.ofNat 64 (k * (j + 1)) = BitVec.ofNat 64 (k * j) + BitVec.ofNat 64 k := by
  rw [show k * (j + 1) = k * j + k by rw [Nat.mul_add, Nat.mul_one]]
  first
    | exact BitVec.ofNat_add _ _
    | (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)

/-- A list of name handles each of which decodes, decodes (as `G2.AbsSorts.decNs_isSome`, in `decodeN` form). -/
theorem rof_decNs_isSome {st : Store} : ∀ (hs : List Handle), (∀ n ∈ hs, (st.decodeN n).isSome) →
    (st.decNs hs).isSome
  | [], _ => rfl
  | h :: hs, hl => by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hl h (List.mem_cons_self ..))
    obtain ⟨nsF2, hns⟩ := Option.isSome_iff_exists.mp
      (rof_decNs_isSome hs (fun n hn => hl n (List.mem_cons_of_mem _ hn)))
    unfold Store.decNs at hns ⊢
    rw [List.mapM_cons, hn, hns]; rfl

variable [XHost] (T : TierI)

def rcAOf (a : IArgs T RoA) (n gh : Nat) : RcA :=
  ⟨cvAOf T a, [a.a.cvw.getD (2 * a.a.j) 0#64, lAOf T a], a.a.cvR, a.a.R, n, gh, a.a.nA, pushedOf T a⟩

/-- **`rcSig.regs` at the `ib_class_rule_check` call** (`t'` the callee's entry state): `rdi = r13` (the CVG entry),
`rsi` the telescope length, `rdx` the zero-extended `eax` (the rule), `rcx = 24(%rsp)` (`nA`), `r8 = 32(%rsp)` (the
recursor count); `|pushed| < 2^32` from `RoA.regs`'s count bound (`hn32`); `cvR`'s level parameters decode as names
at `σ`, so the list decodes. -/
theorem rcA_of_loop (nd : Nat) (a : IArgs T RoA) (σ : RState) (t' : MachineData) (n gh : Nat) (rax : BitVec 64)
    (hdi : t'.regs.rdi.toBitVec = cvAOf T a) (hsi : t'.regs.rsi.toBitVec.toNat = n)
    (hdx : t'.regs.rdx.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 rax)) (hrax : rax.toNat = gh)
    (hgh32 : gh < 2 ^ 32) (hcx : t'.regs.rcx.toBitVec = a.a.nA)
    (h8 : t'.regs.r8.toBitVec = BitVec.ofNat 64 a.a.cvGs.length)
    (hin : LpsIn a.a.R (lAOf T a) a.a.cvR.lps) (hlive : LiveE σ.store gh) (hn32 : a.a.cvGs.length < 2 ^ 32)
    (hnames : ∀ n ∈ a.a.cvR.lps, (σ.store.decodeN n).isSome) :
    (rcSig nd).regs σ (rcAOf T a n gh) t' := by
  refine ⟨hdi, hsi, ?_, hcx, ?_, rfl, hin, hlive, ?_, rof_decNs_isSome _ hnames⟩
  · show t'.regs.rdx.toBitVec.toNat = gh
    rw [hdx]; exact zext32_toNat hrax hgh32
  · show t'.regs.r8.toBitVec.toNat = (a.a.cvGs.map (·.name)).length
    rw [h8, List.length_map]; exact ofNat64_toNat hn32
  · show (a.a.cvGs.map (·.name)).length < 2 ^ 32
    rw [List.length_map]; exact hn32

theorem loopRegs_step (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T RoA) (t s s' : MachineData)
    {j : Nat} {σj σ1 σ2 σ3 : RState} {xj x1 x2 x3 : KImg T.V} {φj φ1 φ2 φ3 : Nat}
    {rtj rt1 rt2 rt3 : BitVec 64} {acc : List Handle} {as : List (BitVec 64)} {rl gh : Handle} {n : Nat}
    (hL : LoopRegs T mode nd a t s ⟨j, σj, xj, φj, rtj, acc, as⟩) (hj : j < nOf T a)
    (hm1 : @paramLevelsMkF2 RState T.I a.a.cvR.lps σj = .ok (rl, σ1))
    (hm2 : @classGenRuleF2 RState T.I a.a.g a.a.q.rd.recCls a.a.cvGs rl a.a.c ((xsOf T a).getD j default) σ1 =
      .ok (some gh, σ2))
    (hm3 : @classRuleCheckF2 RState T.I mode a.fe (pushedOf T a) a.a.cvR n gh σ2 = .ok ((), σ3))
    (hn : n = a.a.g.nP + a.a.g.slots.length + ((xsOf T a)[j]'hj).nF)
    (hrep3 : KRep T.V a.fe x3 σ3) (hgeo1 : IGeom T xj x1) (hgeo2 : IGeom T x1 x2) (hgeo3 : IGeom T x2 x3)
    (hka3 : KAcc T.V a.S a.B x3) (hext1 : σj.store.Ext σ1.store) (hext2 : σ1.store.Ext σ2.store)
    (hext3 : σ2.store.Ext σ3.store) (hφ1 : φ1 ≤ φj) (hφ2 : φ2 ≤ φ1) (hφ3 : φ3 ≤ φ2)
    (hext1_pk : ConLecheX86.F2.Prove.F7.KPadsKept σj.store σ1.store xj.img x1.img)
    (hext2_pk : ConLecheX86.F2.Prove.F7.KPadsKept σ1.store σ2.store x1.img x2.img)
    (hext3_pk : ConLecheX86.F2.Prove.F7.KPadsKept σ2.store σ3.store x2.img x3.img)
    (hrt1 : rtj.toNat ≤ rt1.toNat) (hrt2 : rt1.toNat ≤ rt2.toNat) (hrt3 : rt2.toNat ≤ rt3.toNat)
    (hroom3 : IbRoomOK a.rb rt3 a.rl) (hgh32 : gh < 2 ^ 32) (hlive2 : LiveE σ2.store gh)
    (hsp : s'.regs.rsp = s.regs.rsp) (hbx : s'.regs.rbx.toBitVec = s.regs.rbx.toBitVec + 24#64)
    (h12 : s'.regs.r12.toBitVec = s.regs.r12.toBitVec + 4#64)
    (hbp : s'.regs.rbp.toBitVec = s.regs.rbp.toBitVec - 1#64)
    (h13 : s'.regs.r13 = s.regs.r13) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hdf : s'.df = false) (hkept : Kept t s') :
    LoopRegs T mode nd a t s' ⟨j + 1, σ3, x3, φ3, rt3, acc ++ [gh], as⟩ := by
  unfold LoopRegs at hL ⊢
  obtain ⟨htsp, hbx0, hbp0, h120, h130, h140, h150, -, -, hS', hB', hex, hal, hGf, hasl, ht8,
    hwr, hjle, hacl, hac32, haclive, hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ := hL
  dsimp only at hbx0 hbp0 h120 hjle hacl hac32 haclive hdone hrep hgeo hka hext hφ hext_pk hrt hroom ⊢
  have hxj : (xsOf T a).getD j default = (xsOf T a)[j]'hj := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [hxj] at hm2
  rw [hn] at hm3
  have hext13 : σj.store.Ext σ3.store := hext1.trans (hext2.trans hext3)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hdf, hkept, hS', hB', hex, hal, hGf, hasl, ht8, hwr, ?_, ?_, ?_, ?_,
    hdone.step hj hm1 hm2 hm3, hrep3, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo2 hgeo3)), hka3,
    hext.trans hext13, Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)),
    ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext13 hext_pk
      (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 (hext2.trans hext3) hext1_pk
        (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk)), ?_, hroom3⟩
  · rw [htsp, hsp]
  · rw [hbx, hbx0, ofNat64_succ_mul 24 j]
    first
      | (simp only [BitVec.add_assoc]; done)
      | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [hbp]
    have hb1 : 1 ≤ s.regs.rbp.toBitVec.toNat := by lia
    have hbl := s.regs.rbp.toBitVec.isLt
    first
      | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      | (rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  · rw [h12, h120, ofNat64_succ_mul 4 j]
    first
      | (simp only [BitVec.add_assoc]; done)
      | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [h13, h130]
  · rw [h14, h140]
  · rw [h15, h150]
  · lia
  · first
      | (rw [List.length_append, hacl]; rfl)
      | simp [hacl]
  · intro h hh
    rcases List.mem_append.1 hh with h1 | h1
    · exact hac32 h h1
    · rw [List.mem_singleton.1 h1]; exact hgh32
  · intro h hh
    rcases List.mem_append.1 hh with h1 | h1
    · exact (haclive h h1).ext hext13
    · rw [List.mem_singleton.1 h1]; exact hlive2.ext hext3
  · lia

end ConLecheX86.F2.Prove.F11.G4.P7.RulesOf
