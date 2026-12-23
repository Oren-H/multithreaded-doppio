import ConLecheX86.F2.Prove.F11.CcvBridge
import ConLecheX86.F2.Prove.F9.LpsNodup
import ConLecheX86.Prove.F9.LpsNodupRO
import ConLecheX86.Prove.F9.ArmsBridgeEnv
import ConLecheX86.Compose.Bridge.RefineRes
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F11.CcvBridgeR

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

namespace ConLecheX86.F2.Prove.F11.LpsTier
open_if_ns ConLecheX86.Prove.F11

theorem wordsRO3 (a : BitVec 64) (ws : List (BitVec 64)) (l k : Nat) (hl : l ≤ ws.length) :
    (a ↦₆₄ᵣ* ws) = (a ↦₆₄ᵣ* ws.take l) ∗ ((a + BitVec.ofNat 64 (8 * l)) ↦₆₄ᵣ* (ws.drop l).take k) ∗
      ((a + BitVec.ofNat 64 (8 * l) + BitVec.ofNat 64 (8 * ((ws.drop l).take k).length)) ↦₆₄ᵣ*
        (ws.drop l).drop k) := by
  have e1 : (ws.take l).length = l := by rw [List.length_take]; omega
  conv => lhs; rw [← List.take_append_drop l ws, ← List.take_append_drop k (ws.drop l)]
  rw [WordList.wordsRO_append, WordList.wordsRO_append, e1]

variable [XHost] (T : TierI)

/-- The tier's `W` without the slice of BLOCK from word `l`, `k` words long (the F11 analogue of the arms'
`declRest`): its pure part, the knot's cells, the room, and BLOCK's words before and after the slice. -/
def ccvRest (S B : BitVec 64) (d : CcvD) (s : RState) (g : CcvG T) (l k : Nat) : SepProp :=
  ⌜CcvQ T S B d s g⌝ ∗ (KCells T.V S B g.x ∗ KnotWords S g.lim g.φ false ∗
    IbRoom S d.rb g.rt d.rl ∗ memRegion d.rt0 (g.rt.toNat - d.rt0.toNat) ∗
    (d.b.bb ↦₆₄ᵣ* d.b.bw.take l) ∗
    ((d.b.bb + BitVec.ofNat 64 (8 * l) + BitVec.ofNat 64 (8 * ((d.b.bw.drop l).take k).length)) ↦₆₄ᵣ*
      (d.b.bw.drop l).drop k))

/-- The tier's pre is the slice of BLOCK that holds the list, the rest of `W`, and the stack area. -/
theorem ccvW_lps_eq (S B : BitVec 64) (d : CcvD) (s : RState) (g : CcvG T) (M : SepProp) (l k : Nat)
    (hl : l ≤ d.b.bw.length) :
    (CcvW T S B d s g ∗ M) =
      (((d.b.bb + BitVec.ofNat 64 (8 * l)) ↦₆₄ᵣ* (d.b.bw.drop l).take k) ∗ (ccvRest T S B d s g l k ∗ M)) := by
  simp only [CcvW, CcvCells, ccvRest, Blk.cells]
  rw [wordsRO3 d.b.bb d.b.bw l k hl]
  ac_rfl

/-- **The tier's post from one answer**: the model's
`m` gives `v` and the state `σ'`, the return registers say `v`, `g'` is a growth; then `W` at `σ'`, `g'` with
the stack area is the post. -/
theorem amW_post_intro {A : CcvI} {α β : Type} {sig : CcvI.WSig A α β}
    {m : CcvI.WArgs A α → Except Exit (β × DS A.C)} {y : CcvI.WArgs A α} {t s : MachineData}
    (v : β) (σ' : DS A.C) (g' : A.G) (hm : m y = .ok (v, σ')) (hr : sig.res v σ' s)
    (hg : A.Grows y.σ y.g σ' g') :
    (A.W y.S y.B y.d σ' g' ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      (A.amW sig m).post y t s :=
  fun hh hp => ⟨v, (σ', g'), pure_intro ⟨hm, hr, hg⟩ hh hp⟩

/-- **`lps_nodup` meets the F11 tier's W form.** From the read-only native contract and the one named
hypothesis that the cold interface's `nodupH` is M4a's. -/
theorem lpsNodupW_of_RC (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb) (cap : Nat)
    {l : Int64} (hND : ∀ as, K.nodupH as = ConLecheX86.Model.nodupH as) (h : lpsNodupRC.Meets 0 l) :
    (CcvI.lpsNodupW (T.toCcvR K hlb hf cap)).Meets 0 l := by
  refine meets_refine_res h ?_
  intro y t m R hargs hacc _
  obtain ⟨-, -, ⟨hdi, hsi, ⟨⟨j, hL, hA⟩, hT⟩, -⟩, -, -⟩ := hargs
  have hlen : y.a.cv.lps.length < 2 ^ 32 :=
    (T.toCcvR K hlb hf cap).lps_len y.S y.B y.d y.a.L y.a.cv.lps ⟨⟨j, hL, hA⟩, hT⟩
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
      show ConLecheX86.Prove.F1.Decl.u32At ((y.d.b.bw.drop j).take (lpsWords y.a.cv.lps.length)) 0 (i + 1) = y.a.cv.lps[i]'hi'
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
    refine amW_post_intro (A := T.toCcvR K hlb hf cap) (y := y) (t := t.noMem) (s := s)
      (K.nodupH y.a.cv.lps) y.σ y.g rfl ?_ ((T.toCcvR K hlb hf cap).grows_refl y.σ y.g)
    exact resZ_of_if (by rw [hND]; exact hres.1)

/-- **The result as a consumer uses it**: the pinned text of `lps_nodup`, placed anywhere in any host program,
meets the F11 tier's W form. -/
theorem lpsNodupW_of_text (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb) (cap : Nat)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.lps_nodup k)
    (hND : ∀ as, K.nodupH as = ConLecheX86.Model.nodupH as) :
    (CcvI.lpsNodupW (T.toCcvR K hlb hf cap)).Meets 0 (Kraken.Labels.label! "lps_nodup") :=
  lpsNodupW_of_RC T K hlb hf cap hND (ConLecheX86.F2.Prove.F9.LpsNodup.lps_nodupRO_meets_f2 hk)

end ConLecheX86.F2.Prove.F11.LpsTier

/-! Axiom guards: every theorem of this file on the standard axioms. -/
