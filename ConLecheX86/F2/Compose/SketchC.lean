import ConLecheX86.F2.Prove.F9.ClCheckCapE
import ConLecheX86.F2.Compose.TblF2
import ConLecheX86.F2.Compose.SketchA
import ConLecheX86.F2.Compose.ClosedF2

open Kraken.X64

open X86WP X86WP.Mech X86WP.Heap SepProp
open ConLecheX86.Check
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Entries.BridgeProof
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc)
open ConLecheX86.Prove.F9.Top
open ConLecheX86.F2.Compose.B (C R RO2 tail_placed goalParse_mono htbl_f2 htrd_f2 htbl2_of_htbl)

namespace ConLecheX86.F2.Compose.C

/-! ## 1. The transfer over supported heaps, and the bridge with it -/

/-- **Host transfer over supported heaps**: from the junction at one host of both kinds, held by a heap whose cells
lie in the work region (read-write), the pins and the image (read-only), to the junction at another. -/
def HostTransferS [Host] (code ro : Program) (k0 k1 : Nat) (J : ∀ [XHost], CallArgs → SepProp)
    (a : CallArgs) : Prop :=
  ∀ X1 X2 : XHost, FoldHostOK X1 code ro k0 k1 a → @HostOf code ro X1 →
    FoldHostOK X2 code ro k0 k1 a → @HostOf code ro X2 →
    (SupportedIn (RegionCell code ro k0 k1 a) (@J X1 a) ⊢ @J X2 a)

/-- **The bridge with the supported transfer**: `BridgeH` with `HostTransferS` for `HostTransferH`. -/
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
    ((Wof a + 520#64) ↦₆₄ BitVec.ofNat 64 a.b.size)

structure PartsF2 [XHost] (code ro : Program) (k0 k1 : Nat) extends
    ConLecheX86.F2.Prove.F9.ClCheckCap.PartsCE code ro k0 k1 where
  fr_post2 : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.inp a.b.size →
    a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
    GrantAcc code ro k0 k1 a → frC.res (frx a) e e' → ConLecheX86.Hand.Own.PinCells.PinsAt a →
    frC.post (frx a) e e' ∗ FrF a ⊢
      SupportedIn (RegionCell code ro k0 k1 a)
          (FrontOutE (M a).I (E a) a.b a.pb (Wof a) (B a) (lo a) e ∗ TierIn a) ∗
        KeepCells a (top a) (B a) ∗ anyHeap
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
      (fun σ g => ((L a).bnd (Wof a) (B a) σ g).small = 0 ∨ (L a).Tiled σ g)
      a.b a.pb (Wof a) (B a) (lo a) e ∗ anyHeap

/-! ## 4. The two walks over `PartsF2`, and the sketch -/

def ParseWalkF2 : Prop :=
  ∀ [XHost] [HostOf C R] {k : Nat}, XInfixAt ConLecheX86.F2.Entries.tail k → ∀ (k0 k1 : Nat),
    Code C k0 → Code R k1 → ∀ P : PartsF2 C R k0 k1, ConLecheX86.Prove.F9.ClCheck.ExitsAt →
    GoalParse C R k0 k1 (fun a => SupportedIn (RegionCell C R k0 k1 a) (JP P.toPartsCE a))

def FoldWalkF2 : Prop :=
  ∀ [XHost] [HostOf C R] {k : Nat}, XInfixAt ConLecheX86.F2.Entries.tail k → ∀ (k0 k1 : Nat),
    Code C k0 → Code R k1 → ∀ (P : PartsF2 C R k0 k1) (J : ∀ [XHost], CallArgs → SepProp),
    (∀ a, J a ⊢ JP P.toPartsCE a) →
    (∀ a, RO2 C R k0 k1 a ⊢ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 C R k0 k1 a) →
    RdOK ConLecheX86.Prove.F9.PinsC.tblAddr (4 * ConLecheX86.Prove.F9.PinsC.natOpWords.length) →
    ConLecheX86.Prove.F9.ClCheck.ExitsAt →
    GoalFold C R k0 k1 (InvOfH C R k0 k1 J)

/-- The junction of Sketch C: `JOfPartsC` of the supplier's parts. -/
def JC (S : ∀ (k0 k1 : Nat) [XHost] [HostOf C R], Code C k0 → Code R k1 → PartsF2 C R k0 k1) (k0 k1 : Nat) :
    ∀ [XHost], CallArgs → SepProp :=
  JOfPartsC (fun hc hr => (S k0 k1 hc hr).toPartsCE)

end ConLecheX86.F2.Compose.C
