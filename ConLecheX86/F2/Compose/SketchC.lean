import ConLecheX86.F2.Prove.F9.ClCheckCapE
import ConLecheX86.F2.Compose.SketchB2
import ConLecheX86.F2.Compose.AgainCells
import ConLecheX86.F2.Compose.FrPost.AreasZero
import ConLecheX86.F2.Entries.FrontAt
import ConLecheX86.F2.Entries.InvariantH
import ConLecheX86.F2.Tables.NatOpTbl
import ConLecheX86.Prove.F9.ClFixed
import ConLecheX86.Check.ClosedTail

open Kraken.X64

open X86WP X86WP.Mech X86WP.Heap SepProp
open ConLecheX86.Check
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Entries.BridgeProof
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc)
open ConLecheX86.Prove.F9.Top
open ConLecheX86.F2.Compose.B (RO2 goalParse_mono htbl2_of_htbl)

namespace ConLecheX86.F2.Compose.C

/-! ## 1. The transfer over supported heaps, and the bridge with it -/

/-- **Host transfer over supported heaps**: from the junction at one host of both kinds, held by a heap whose cells
lie in the work region (read-write), the pins and the image (read-only), to the junction at another. -/
def HostTransferS [Host] (code ro : Program) (k0 k1 : Nat) (J : ∀ [XHost], CallArgs → SepProp)
    (a : CallArgs) : Prop :=
  ∀ X1 X2 : XHost, FoldHostOK X1 code ro k0 k1 a → @HostOf code ro X1 →
    FoldHostOK X2 code ro k0 k1 a → @HostOf code ro X2 →
    (SupportedIn (RegionCell code ro k0 k1 a) (@J X1 a) ⊢ @J X2 a)

def BridgeS [Host] (code ro : Program) (k0 k1 : Nat) (J : ∀ [XHost], CallArgs → SepProp) : Prop :=
  ∀ (a : CallArgs) (X1 : XHost) (m : Mem 64) (w : List (BitVec 8)),
    FoldHostOK X1 code ro k0 k1 a → @HostOf code ro X1 →
    (SupportedIn (RegionCell code ro k0 k1 a) (@J X1 a) ∗ anyHeap).Satisfies m →
    WorkBytes m a w →
    (pointsToBytesRO a.pins (bytesOf a.pb) ∗ textImage code ro k0 k1 ∗ anyHeap).Satisfies m →
    HostTransferS code ro k0 k1 J a →
    InvOfH code ro k0 k1 J a w

/-- **The bridge holds of every junction**. -/
theorem bridgeS [Host] (code ro : Program) (k0 k1 : Nat) (J : ∀ [XHost], CallArgs → SepProp) :
    BridgeS code ro k0 k1 J := by
  intro a X1 m w hX1 hH1 hm1 hwb hm3 hT
  refine ⟨hwb.1, fun X hX hH h hh => ?_⟩
  obtain ⟨H, ⟨h1, h2, -, rfl, ⟨hJ, hsupp, hmap⟩, -⟩, hK⟩ := hm1
  obtain ⟨Hm, ⟨hp', hr', hd', rfl, hP', hi', ha', -, rfl, hI', -⟩, hKm⟩ := hm3
  obtain ⟨hw, hr, hdw, rfl, hW, hp, hi, hdp, rfl, hP, hI⟩ := hh
  have sub : ∀ x c, h1.phys x = some c → (hw.union (hp.union hi)).phys x = some c := by
    intro x c hc
    have hmx := hK x c (union_phys_left hc)
    have hrc := hsupp x c hc
    cases c with
    | rw b =>
      obtain ⟨i, hi0, hxe⟩ := hrc
      have hiw : i < w.length := by rw [hwb.1]; exact hi0
      rw [eq_add_of_toNat hxe] at hmx ⊢
      have hb := byte_eq hmx (hwb.2 i hiw)
      subst hb
      exact union_phys_left (ptb_cell w a.work hw hW i hiw)
    | ro b =>
      rcases hrc with ⟨j, hj0, hxe⟩ | himg
      · have hj : j < (bytesOf a.pb).length := by rw [bytesOf_length]; exact hj0
        rw [eq_add_of_toNat hxe] at hmx ⊢
        have hm' := hKm _ _ (union_phys_left (ptbRO_cell _ a.pins hp' hP' j hj))
        have hb := byte_eq hmx hm'
        subst hb
        exact union_phys_right_of hdw (union_phys_left (ptbRO_cell _ a.pins hp hP j hj))
      · obtain ⟨v, hv⟩ := textImage_cell himg
        have hm' := hKm _ _ (union_phys_right_of hd' (union_phys_left (hv hi' hI')))
        have hb := byte_eq hmx hm'
        subst hb
        exact union_phys_right_of hdw (union_phys_right_of hdp (hv hi hI))
  let h' : Heap := ⟨fun x => match h1.phys x with
    | some (.rw _) => none
    | _ => (hw.union (hp.union hi)).phys x, (hw.union (hp.union hi)).mapped⟩
  refine ⟨h1, h', ⟨fun x => ?_, fun x => Or.inl (hmap x)⟩, ?_,
    hT X1 X hX1 hH1 hX hH h1 ⟨hJ, hsupp, hmap⟩, trivial⟩
  · show Heap.CellDisjoint (h1.phys x) (match h1.phys x with
      | some (.rw _) => none
      | _ => (hw.union (hp.union hi)).phys x)
    rcases hc : h1.phys x with _ | ⟨b⟩ | ⟨b⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨b, rfl, sub x _ hc⟩)
  · apply Heap.ext <;> funext x
    · show _ = (h1.phys x).or (match h1.phys x with
        | some (.rw _) => none
        | _ => (hw.union (hp.union hi)).phys x)
      rcases hc : h1.phys x with _ | ⟨b⟩ | ⟨b⟩
      · rfl
      · exact (sub x _ hc).trans rfl
      · exact (sub x _ hc).trans rfl
    · show _ = (h1.mapped x || (hw.union (hp.union hi)).mapped x)
      rw [hmap x]; rfl

/-! ## 2. The kernel on isa's point: the ORDER pattern -/

/-! ## 3. The parts the walks need: `PartsF2`, an added structure -/

def KeepCells (a : CallArgs) (top B : BitVec 64) : SepProp :=
  ((Wof a + 1216#64) ↦₆₄ top) ∗ ((Wof a + 2144#64) ↦₆₄ B) ∗
    (∃∗ v : BitVec 64, (Wof a + 4088#64) ↦₆₄ v) ∗ ((Wof a + 512#64) ↦₆₄ Wof a) ∗
    ((Wof a + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof a)) ∗ ((Wof a + 1408#64) ↦₆₄ a.inp) ∗
    ((Wof a + 520#64) ↦₆₄ BitVec.ofNat 64 a.b.size) ∗ ConLecheX86.F2.Compose.Again0 (Wof a)

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

structure PartsF2 [XHost] (code ro : Program) (k0 k1 : Nat) extends
    ConLecheX86.F2.Prove.F9.ClCheckCap.PartsCE code ro k0 k1 where
  /-- What the junction says of `fr_main`'s whole ghost: `E` of its layout, and where DECL, BLOCK and ORDER lie. -/
  Q : ∀ a, FrontGhost (M a).I → Prop
  Q_E : ∀ a q, Q a q → E a q.g0
  fr_post2 : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.inp a.b.size →
    a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
    GrantAcc code ro k0 k1 a → frC.res (frx a) e e' → ConLecheX86.Hand.Own.PinCells.PinsAt a →
    frC.post (frx a) e e' ∗ FrF a ⊢
      SupportedIn (RegionCell code ro k0 k1 a)
          (ConLecheX86.F2.Compose.FrPost.AreasZero.meet ((ConLecheX86.F2.Entries.FrontOutQ (M a).I (Q a) a.b a.pb (Wof a) (B a) (lo a) e ∗ TierIn a) ∗ anyHeap)
            (ConLecheX86.F2.Compose.FrPost.AreasZero.AreasZ a ∗ anyHeap)) ∗
        KeepCells a (top a) (B a) ∗ anyHeap
  /-- The frame around `fr_main` holds the word 0 that an exit for want of room looks at. -/
  fr_off : ∀ a, FrF a ⊢ ((Wof a + 57741312#64) ↦₆₄ 0#64) ∗ anyHeap
  /-- This word lies in the work region. -/
  again_in : ∀ a, ElOK a → 57741320 ≤ Lof a
  /-- The return cell `[top - 8, top)` lies in the work region. -/
  ret_in : ∀ a, BootOK a → ElOK a → SliceOk a.work a.wlen → ∀ j, j < 8 →
    InBlock a.work a.wlen (((top a - 8#64).toNat + j) % 2 ^ 64)
  /-- `cap_tiers`' access facts without `GrantAcc` (the fold's host does not read the input). -/
  ct_acc2 : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.work a.wlen →
    WrOK (Wof a) (ConLecheX86.Prove.F9.ClCheck.Lof a) → ctC.acc (ctx a) e
  /-- `cap_tiers`' post without `GrantAcc`. -/
  ct_post2 : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.work a.wlen →
    ctC.res (ctx a) e e' →
    ctC.post (ctx a) e e' ∗ CtF a ⊢ ConLecheX86.Prove.F9.ClCheckCap.FrontOutT (M a).I (tier a) (TierOk a) (L a).LiveF
      (fun σ g => ConLecheX86.Prove.F9.Decl.Cap16Fold.FoldStart (M a).I (L a) (Wof a) (B a) σ g)
      a.b a.pb (Wof a) (B a) (lo a) e ∗ anyHeap

/-! ## 4. The two walks over `PartsF2`, and the sketch -/

end ConLecheX86.F2.Compose.C
