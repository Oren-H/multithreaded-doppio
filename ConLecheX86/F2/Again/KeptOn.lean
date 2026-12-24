import ConLecheX86.F2.Again.FirstRuns
import ConLecheX86.F2.Again.SecondFront
import ConLecheX86.F2.Again.NarrowStart

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Isa.OutKeep
open ConLecheX86.Isa.Loose
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.HostT2
open ConLecheX86.F2.Entries (RegionCell)

namespace ConLecheX86.F2.Again
open Narrow

theorem inList_in {p : BitVec 64} {n : Nat} {x : BitVec 64} (h : InList p n x) : InRegion p n x := by
  obtain ⟨j, hj, rfl⟩ := h
  unfold InRegion
  have : (p + BitVec.ofNat 64 j - p).toNat ≤ j := by
    rw [show p + BitVec.ofNat 64 j - p = BitVec.ofNat 64 j by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  lia

theorem byKind_region [Host] {code ro : Program} {k0 k1 : Nat} (x : CallArgs) : ByKind (RegionCell code ro k0 k1 x) :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩

variable [XHost]

theorem outside1_may {x : CallArgs} {q : FrontGhost (MMi x).I} (ht : (imgAt x q).top = (storeAt x q).top) (n : BitVec 64)
    (h : Outside1 (placesOf x q) n.toNat) : FirstMay x q n.toNat := by
  have h0 := (outside1_iff _ _).mp h
  have k : ∀ r ∈ keptParts (placesOf x q), ¬ InRegion r.1 r.2 n := h0.2
  have mem : ∀ r ∈ [((placesOf x q).S + 8192#64, 4 * (placesOf x q).nh), ((placesOf x q).ib, (placesOf x q).n), ((placesOf x q).db, (placesOf x q).dl), ((placesOf x q).bb, (placesOf x q).bl),
      ((placesOf x q).ob, (placesOf x q).ol), ((placesOf x q).B, 4 * (placesOf x q).top)], ¬ InRegion r.1 r.2 n := fun r hr => k r (List.mem_append_right _ hr)
  have e : BitVec.ofNat 64 n.toNat = n := by simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [e]; exact fun h1 => mem ((placesOf x q).db, (placesOf x q).dl) (by simp) (inList_in h1)
  · rw [e]; exact fun h1 => mem ((placesOf x q).bb, (placesOf x q).bl) (by simp) (inList_in h1)
  · rw [e]; exact fun h1 => mem ((placesOf x q).ob, (placesOf x q).ol) (by simp) (inList_in h1)
  · rw [e]; exact fun h1 => mem ((placesOf x q).S + 8192#64, 4 * (placesOf x q).nh) (by simp) (inList_in h1)
  · rw [e]; exact fun h1 => absurd (inList_in h1) (by have := mem ((placesOf x q).B, 4 * (placesOf x q).top) (by simp); rw [ht]; exact this)
  · obtain ⟨j, hj, hn⟩ := inList_of h0.1
    have e2 := congrArg BitVec.toNat hn
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at e2
    exact ⟨j, hj, (show n.toNat = ((placesOf x q).W.toNat + j) % 2 ^ 64 by lia)⟩

theorem may_same {x : CallArgs} {q q' : FrontGhost (MMi x).I} (h : SameWitness q q') (ht : (imgAt x q').top = (imgAt x q).top) : part x q' = part x q := by
  funext n
  have h1 : (viewImg x q'.g0).img.top = (viewImg x q.g0).img.top := ht
  have h2 : (viewImg x q'.g0).hs.length = (viewImg x q.g0).hs.length := congrArg List.length h.hs
  unfold part firstW firstQ
  rw [h1, h2, h.st, h.d, h.ob, h.os]

end ConLecheX86.F2.Again
