import ConLecheX86.F2.Compose.Bridge.LpsTier
import ConLecheX86.F2.Prove.F11.CcvBridgeE
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F11.CcvBridgeR
import ConLecheX86.F2.Prove.F9.LpsNodup

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost MemRd XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack)
open ConLecheX86.F2.Prove.F9.Arms (CcvI)
open ConLecheX86.Prove.F9.Arms (resZ)
open ConLecheX86.Prove.F9.Arms.BridgeEnv (resZ_of_if getD_slice)
open ConLecheX86.Prove.F9.LpsNodup (lpsNodupRC)
open ConLecheX86.Prove.F1.Decl (lpsWords)
open ConLecheX86.Compose.Bridge.RefineRes (meets_refine_res)
open ConLecheX86.F2.Prove.F11.LpsTier (ccvRest ccvW_lps_eq amW_post_intro)

namespace ConLecheX86.F2.Prove.F11.LpsTierE
open_if_ns ConLecheX86.Prove.F11

variable [XHost] (T : TierI)

/-- **`lps_nodup` meets the F11 tier's W form AT `toCcvE`**: from the read-only native
contract and the one named hypothesis that the cold interface's `nodupH` is M4a's. The added `Grows` conjunct is
`rfl`, since the return hands back the entry ghost. -/
theorem lpsNodupW_of_RCE (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb) (cap : Nat)
    {l : Int64} (hND : ∀ as, K.nodupH as = ConLecheX86.Model.nodupH as) (h : lpsNodupRC.Meets 0 l) :
    (CcvI.lpsNodupW (T.toCcvE K hlb hf cap)).Meets 0 l := by
  refine meets_refine_res h ?_
  intro y t m R hargs hacc _
  obtain ⟨-, -, ⟨hdi, hsi, ⟨⟨j, hL, hA⟩, hT⟩, -⟩, -, -⟩ := hargs
  have hlen : y.a.cv.lps.length < 2 ^ 32 :=
    (T.toCcvE K hlb hf cap).lps_len y.S y.B y.d y.a.L y.a.cv.lps ⟨⟨j, hL, hA⟩, hT⟩
  have hjk : j + lpsWords y.a.cv.lps.length ≤ y.d.b.bw.length := Nat.le_trans hA.1 hT
  have hlw : ((y.d.b.bw.drop j).take (lpsWords y.a.cv.lps.length)).length =
      lpsWords y.a.cv.lps.length := by
    rw [List.length_take, List.length_drop]; omega
  refine ⟨⟨y.d.b.bb + BitVec.ofNat 64 (8 * j), (y.d.b.bw.drop j).take (lpsWords y.a.cv.lps.length), 0,
      y.a.cv.lps⟩,
    ccvRest T y.S y.B y.d y.σ.core y.g.1 j (lpsWords y.a.cv.lps.length) ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat),
    ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => False.elim h⟩
  · exact Entails.of_eq (ccvW_lps_eq T y.S y.B y.d y.σ.core y.g.1 _ j _ (by omega))
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show t.noMem.regs.rdi.toBitVec =
        y.d.b.bb + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (8 * 0) + 4#64
      rw [hdi, hL]; simp
    · show t.noMem.regs.rsi.toBitVec = BitVec.ofNat 64 y.a.cv.lps.length
      have h64 : y.a.cv.lps.length < 2 ^ 64 := by omega
      apply BitVec.eq_of_toNat_eq
      rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
    · intro i hi
      have hi' : i < y.a.cv.lps.length := hi
      show ConLecheX86.Prove.F1.Decl.u32At
        ((y.d.b.bw.drop j).take (lpsWords y.a.cv.lps.length)) 0 (i + 1) = y.a.cv.lps[i]'hi'
      have e := hA.2.2 i hi'
      have hk : (i + 1) / 2 < lpsWords y.a.cv.lps.length := by unfold lpsWords; omega
      unfold ConLecheX86.Prove.F1.Decl.u32At at e ⊢
      rw [Nat.zero_add, getD_slice _ _ _ _ hk]
      exact e
    · show 0 + lpsWords y.a.cv.lps.length ≤
        ((y.d.b.bw.drop j).take (lpsWords y.a.cv.lps.length)).length
      rw [hlw]; omega
    · show ((y.d.b.bw.drop j).take (lpsWords y.a.cv.lps.length)).length < 2 ^ 58
      rw [hlw]; unfold lpsWords; omega
  · obtain ⟨⟨-, -, hblk⟩, -⟩ := hacc
    show X86WP.RdOK (y.d.b.bb + BitVec.ofNat 64 (8 * j))
      (8 * ((y.d.b.bw.drop j).take (lpsWords y.a.cv.lps.length)).length)
    rw [hlw]
    exact hblk.sub (8 * j) _ (by omega)
  · intro s hres
    refine entails_trans
      (Entails.of_eq (ccvW_lps_eq T y.S y.B y.d y.σ.core y.g.1 _ j _ (by omega)).symm) ?_
    refine amW_post_intro (A := T.toCcvE K hlb hf cap) (y := y) (t := t.noMem) (s := s)
      (K.nodupH y.a.cv.lps) y.σ y.g rfl ?_ ((T.toCcvE K hlb hf cap).grows_refl y.σ y.g)
    exact resZ_of_if (by rw [hND]; exact hres.1)

theorem lpsNodupW_of_textE (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb) (cap : Nat)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.lps_nodup k)
    (hND : ∀ as, K.nodupH as = ConLecheX86.Model.nodupH as) :
    (CcvI.lpsNodupW (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "lps_nodup") :=
  lpsNodupW_of_RCE T K hlb hf cap hND (ConLecheX86.F2.Prove.F9.LpsNodup.lps_nodupRO_meets_f2 hk)

end ConLecheX86.F2.Prove.F11.LpsTierE
