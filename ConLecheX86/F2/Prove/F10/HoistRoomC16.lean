import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import X86WP.Mech.Conseq
import X86WP.Heap.Extra

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep
open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hoistCK hiKeep16)

open ConLecheX86.Prove.F10.HoistC16 (HImg HCells HAcc)
open ConLecheX86.F2.Prove.F10.HoistC16 (OpFlag)

namespace ConLecheX86.F2.Prove.F10.HoistRoom

/-- What `pr_hoist` asks at the call when its area may be longer than `hx` bytes: `HNeeds` with the first `hx` bytes zero
in the place of all. -/
structure HNeeds (st : Store) (img : StoreImg2) (all : Array DeclH) (d : DeclImg) (hi : HImg) : Prop where
  zero : ∃ rest, hi.area = List.replicate hi.hx 0 ++ rest
  cap28 : d.cap ≤ 2 ^ 28
  bcap30 : d.bcap ≤ 2 ^ 30
  dec : ∀ d ∈ all.toList, (st.decD d).isSome
  flags : ∀ d ∈ all.toList, ∀ n ∈ namesH d, OpFlag img.us st n

variable [XHost]

/-- The hoist view of an area that may be longer than the bytes `pr_hoist` uses. -/
def hoistV : ConLecheX86.F2.Prove.F10.Prep.HoistSpec where
  Img := HImg
  cells := HCells
  needs st img all d hi := HNeeds st img all d hi
  acc := HAcc

/-- **The contract over exactly `hx` bytes gives the contract over an area with room behind them.** -/
theorem hoistV_meets {dh : Nat} {e : Int64} (h : (hoistCK HoistC16.hoistV hiKeep16).Meets dh e) :
    (hoistCK hoistV hiKeep16).Meets dh e := by
  refine Contract.Meets.refine h fun y t m R hargs hacc _ => ?_
  obtain ⟨st, img, all, d, o, hi⟩ := y
  obtain ⟨hok, hd, hn, hm, ho⟩ := hargs
  obtain ⟨⟨rest, hz⟩, h28, h30, hdec, hfl⟩ := hn
  obtain ⟨hb, hx, hx34, area⟩ := hi
  obtain ⟨ha1, ha2, ha3, haW, haR⟩ := hacc
  simp only at hz
  subst hz
  have hlen : (List.replicate hx (0#8) ++ rest).length = hx + rest.length := by
    rw [List.length_append, List.length_replicate]
  refine ⟨⟨st, img, all, d, o, ⟨hb, hx, hx34, List.replicate hx 0⟩⟩, (hb + BitVec.ofNat 64 hx) ↦ₛ rest, ?_,
    ⟨hok, hd, ⟨rfl, h28, h30, hdec, hfl⟩, hm, ho⟩, ⟨ha1, ha2, ha3, ?_, haR⟩, fun s => ?_, fun _ h => h, fun _ _ h => h⟩
  · simp only [hoistCK, hoistC, HoistC16.hoistV, hoistV, HCells]
    rw [pointsToBytes_append, List.length_replicate]
    xent
  · have h1 : WrOK hb (List.replicate hx (0#8) ++ rest).length := haW
    rw [hlen] at h1
    have h2 := h1.sub 0 hx (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h2
    show WrOK hb (List.replicate hx (0#8)).length
    rw [List.length_replicate]; exact h2
  · simp only [hoistCK, hoistC, HoistC16.hoistV, hoistV]
    rw [sepExists_sepConj]
    refine sepExists_elim fun ord => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun hi' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ?_
    obtain ⟨hb', hx', hx34', area'⟩ := hi'
    obtain ⟨h4W, h4R⟩ := h4
    simp only at h5 h6 h7
    subst h5 h7
    rw [List.length_replicate] at h6
    refine entails_trans ?_ (sepExists_intro ord)
    refine entails_trans ?_ (sepExists_intro (⟨hb', hx', hx34', area' ++ rest⟩ : HImg))
    have hl : (area' ++ rest).length = (List.replicate hx' (0#8) ++ rest).length := by
      rw [List.length_append, hlen, h6]
    refine entails_trans ?_ (pure_intro ⟨h1, h2, h3, ⟨?_, h4R⟩, rfl, hl, rfl⟩)
    · simp only [HCells]
      rw [pointsToBytes_append, h6]
      xent
    · show WrOK hb' (area' ++ rest).length
      rw [hl]; exact haW

end ConLecheX86.F2.Prove.F10.HoistRoom
