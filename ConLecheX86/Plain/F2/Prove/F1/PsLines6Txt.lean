import ConLecheX86.Plain.F2.Prove.F1.PsLines2PiEnd

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open X86WP.Heap
open ConLecheX86.Prove.F1 (bytesU)
open ConLecheX86.Prove.F1.PsLines (Win win_app' lamPre)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2

/-- The words with the fixed bytes at `S + 2425240`, in the order of the text's entry. -/
def ktxt : List (BitVec 64) :=
  [4189022105632443005#64, 7021797253479860861#64, 8879447468495610412#64, 5292403994137289250#64, 7306002128582960750#64, 2462380979696001382#64,
   4189044075680375340#64, 4189022123868430892#64, 4189022137156379180#64, 7883870255769937518#64, 3180232282865233008#64, 7955927849807865454#64,
   7163375912435151987#64, 2482725170279379053#64, 8391088163802539630#64, 7813865515740522866#64, 7071349854538394732#64, 7380917594983001705#64,
   7018408550048866927#64, 8026015058879605877#64, 7813865651801039471#64, 7071262891418674025#64, 8391171928546222703#64, 8388345085396282697#64,
   7598263559171744367#64, 7163375912435151971#64]

/-- Every byte of `F` lies in a load of `ws` and is that byte of its word. -/
def covers (ws : List (Nat × BitVec 64)) (F : List UInt8) : Bool :=
  (List.range F.length).all fun i => ws.any fun w => decide (w.1 ≤ i) && decide (i < w.1 + 8) && (byteAt w.2 (i - w.1) == (F.getD i 0).toNat)

/-- **The loads give the text.** -/
theorem win_covers {L : List (BitVec 8)} {o : Nat} {ws : List (Nat × BitVec 64)} {F : List UInt8} (hc : covers ws F = true)
    (hL : ∀ w ∈ ws, o + w.1 + 8 ≤ L.length) (hw : ∀ w ∈ ws, win L (o + w.1) = w.2) : Win (bytesU L) o F := by
  have key : ∀ i (hi : i < F.length), ∃ h : o + i < L.length, UInt8.ofBitVec (L[o + i]'h) = F[i] := by
    intro i hi
    have h1 := List.all_eq_true.1 hc i (List.mem_range.2 hi)
    obtain ⟨w, hm, h2⟩ := List.any_eq_true.1 h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
    obtain ⟨⟨h3, h4⟩, h5⟩ := h2
    have hl := hL w hm
    refine ⟨by omega, ?_⟩
    rw [← hw w hm, byteAt_win (by omega) (by omega)] at h5
    have e : o + w.1 + (i - w.1) = o + i := by omega
    simp only [e] at h5
    apply UInt8.toNat_inj.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h5
    exact h5
  unfold Win
  have hlen : ((bytesU L).drop o).take F.length = F := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < F.length
    · obtain ⟨h, h6⟩ := key i hi
      rw [List.getElem?_take_of_lt hi, List.getElem?_drop, bytesU, List.getElem?_map, List.getElem?_eq_getElem h, List.getElem?_eq_getElem hi]
      exact congrArg some h6
    · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by omega)]
  exact hlen

/-- The loads behind a lambda line's id, by the binder's kind; the last is the one that ends at the body's number. -/
def lamWs : BinderInfoRec → List (Nat × BitVec 64)
  | .default => [(0, 8879447468495610412#64), (8, 5292403994137289250#64), (16, 7306002128582960750#64), (24, 2462380979696001382#64), (30, 4189044075680375340#64)]
  | .implicit => [(0, 8879447468495610412#64), (8, 5292403994137289250#64), (16, 7883870255769937518#64), (24, 3180232282865233008#64), (31, 4189044075680375340#64)]
  | .instImplicit => [(0, 8879447468495610412#64), (8, 5292403994137289250#64), (16, 7955927849807865454#64), (24, 7163375912435151987#64),
      (27, 2482725170279379053#64), (35, 4189044075680375340#64)]
  | .strictImplicit => [(0, 8879447468495610412#64), (8, 5292403994137289250#64), (16, 8391088163802539630#64), (24, 7813865515740522866#64),
      (29, 2482725170279379053#64), (37, 4189044075680375340#64)]

/-- The loads behind an arrow line's first six bytes, by the binder's kind; the last is the one that ends at the body's number. -/
def piWs : BinderInfoRec → List (Nat × BitVec 64)
  | .default => [(0, 7071349854538394732#64), (8, 7380917594983001705#64), (16, 7018408550048866927#64), (24, 8026015058879605877#64), (28, 4189044075680375340#64)]
  | .implicit => [(0, 7071349854538394732#64), (8, 7380917594983001705#64), (16, 7813865651801039471#64), (24, 7071262891418674025#64), (29, 4189044075680375340#64)]
  | .instImplicit => [(0, 7071349854538394732#64), (8, 7380917594983001705#64), (16, 8391171928546222703#64), (24, 8388345085396282697#64),
      (25, 2482725170279379053#64), (33, 4189044075680375340#64)]
  | .strictImplicit => [(0, 7071349854538394732#64), (8, 7380917594983001705#64), (16, 7598263559171744367#64), (24, 7163375912435151971#64),
      (27, 2482725170279379053#64), (35, 4189044075680375340#64)]

theorem lamWs_covers (bi : BinderInfoRec) : covers (lamWs bi) (kLam1 ++ biText bi ++ [0x22] ++ kBody.drop 1) = true := by
  cases bi <;> decide

theorem piWs_covers (bi : BinderInfoRec) : covers (piWs bi) (kPi0.drop 6 ++ (biText bi ++ [0x22]) ++ kBody.drop 1) = true := by
  cases bi <;> decide

/-- **A lambda line up to the body's number**: the head, the id's text and the loads. -/
theorem lam_fixed [XHost] {L : List (BitVec 8)} {o : Nat} {sI : List UInt8} {bi : BinderInfoRec} (wK : Win (bytesU L) o (kLam0 ++ sI))
    (hL : o + 6 + sI.length + 48 ≤ L.length) (hw : ∀ w ∈ lamWs bi, win L (o + 6 + sI.length + w.1) = w.2) :
    Win (bytesU L) o (lamPre sI bi ++ kBody.drop 1) := by
  have h := win_covers (o := o + 6 + sI.length) (lamWs_covers bi) (fun w hw => by
    have : w.1 ≤ 40 := by cases bi <;> revert w <;> decide
    omega) hw
  have h1 := win_app' wK h (by rw [List.length_append, show kLam0.length = 6 from rfl]; omega)
  simpa only [lamPre, List.append_assoc] using h1

/-- **An arrow line up to the body's number**: its first six bytes and the loads. -/
theorem pi_fixed [XHost] {L : List (BitVec 8)} {o : Nat} {bi : BinderInfoRec} (wK : Win (bytesU L) o (kPi0.take 6))
    (hL : o + 6 + 48 ≤ L.length) (hw : ∀ w ∈ piWs bi, win L (o + 6 + w.1) = w.2) :
    Win (bytesU L) o (kPi0 ++ (biText bi ++ [0x22]) ++ kBody.drop 1) := by
  have h := win_covers (o := o + 6) (piWs_covers bi) (fun w hw => by
    have : w.1 ≤ 40 := by cases bi <;> revert w <;> decide
    omega) hw
  have h1 := win_app' wK h rfl
  have e : kPi0.take 6 ++ (kPi0.drop 6 ++ (biText bi ++ [0x22]) ++ kBody.drop 1) = kPi0 ++ (biText bi ++ [0x22]) ++ kBody.drop 1 := by
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc (kPi0.take 6), List.take_append_drop]
    simp only [List.append_assoc]
  rwa [e] at h1

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
