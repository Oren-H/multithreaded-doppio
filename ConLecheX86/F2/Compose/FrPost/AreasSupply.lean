import ConLecheX86.F2.Compose.Placed
import ConLecheX86.F2.Compose.FrPost.AreasJunction
import ConLecheX86.F2.Compose.HostT2Text
import ConLecheX86.F2.Again.AtEntryText
import ConLecheX86.F2.Again.AtReading

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs Code)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Entries.BridgeProof
open ConLecheX86.F2.Compose.B (C R)
open ConLecheX86.F2.Compose.C (PartsF2 HostTransferS JAC)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.PinsM (ERec2Q)
open ConLecheX86.F2.Compose.HostT ConLecheX86.F2.Compose.HostT2

namespace ConLecheX86.F2.Compose.FrPost.AreasSupply

noncomputable abbrev JARec2 [XHost] (Ti : CallArgs → SepProp) (a : CallArgs) : SepProp :=
  AreasJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a)
    (FrontOutRQ (MMi a).I (ERec2Q a) a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64) ∗ Ti a)
    a (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)

theorem atEntry_rmap (X1 X2 : XHost) (a : CallArgs) (g : (@MMi X1 a).I.G) (fl : Nat) (old : ConLecheX86.Model.Store) (h : @ConLecheX86.F2.Again.AtEntry X1 a g) :
    @ConLecheX86.F2.Again.AtEntry X2 a (rmap X1 X2 a g fl old) := by
  obtain ⟨⟨st, img, tv, lsp, lw, hs, wi, cg, rfl⟩, h⟩ := h
  exact ⟨⟨st, { img with fl := fl, old := old }, tv, lsp, lw, hs, wi, cg, rfl⟩, ⟨h.us, h.app, h.appLg, h.lam, h.lamLg, h.pi, h.piLg, h.gen, h.genLg, h.bv⟩⟩

theorem atReading_rmap (X1 X2 : XHost) (a : CallArgs) (q : ConLecheX86.Prove.F9.Top.FrontGhost (@MMi X1 a).I) (fl : Nat) (old : ConLecheX86.Model.Store) (h : @ConLecheX86.F2.Again.AtReadingQ X1 a q) :
    @ConLecheX86.F2.Again.AtReadingQ X2 a ⟨q.σ0, rmap X1 X2 a q.g0 fl old, q.rs, q.d, q.ob, q.os⟩ := h

/-- **The front's output with the fact about its ghost goes from host to host**, on the same heap: `HostT2.frontOut_transfer`'s proof. -/
theorem frontOutQ_transfer [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (X1 X2 : XHost) (hX1 : FoldHostOK X1 code ro k0 k1 a)
    (hX2 : FoldHostOK X2 code ro k0 k1 a) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (r : BitVec 64) :
    SupportedIn (RegionCell code ro k0 k1 a)
      (@FrontOutRQ X1 (@MMi X1 a).I (@ERec2Q X1 a) a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) r) ⊢
    @FrontOutRQ X2 (@MMi X2 a).I (@ERec2Q X2 a) a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) r := by
  rintro _ ⟨⟨q, hq⟩, hs, -⟩
  obtain ⟨h1, h2, hd, rfl, ⟨rfl, ⟨hfr, hsh, hlen, hrv, hlv, hlo, hacc, hrd⟩, hE⟩, hC⟩ := hq
  obtain ⟨h3, h4, hd2, rfl, ⟨h5, h6, hd3, rfl, ⟨h7, h8, hd4, rfl, hDecl, hV⟩, hOrd⟩, hMem⟩ := hC
  have hs2 := supp_union_right hd hs
  have hs3 := supp_union_left hs2
  have hs5 := supp_union_left hs3
  have hs7 := supp_union_left hs5
  have hs8 := supp_union_right hd4 hs5
  have hs6 := supp_union_right hd3 hs3
  have hV2 := vw_transfer X1 X2 hX1 (Q := fun _ => True) hX2.part (freeQ_true a) hok (g := q.g0) hE.1.2 hacc.1 hV hs8 (fun _ _ _ => Or.inl trivial)
    (ConLecheX86.Prove.Store.Retie.none _ _) (fun _ _ _ => trivial) (fun _ _ => trivial)
  have hA2 := acc_part (Q := fun _ => True) X1 X2 hX2.part (freeQ_true a) hok hacc.1
  have hD2 := declAcc_transfer X2 hX2 (state_bound hok) hDecl hs7
  have hR2 := rdOK_orderCells hX2 hOrd hs6
  exact ⟨⟨q.σ0, rmap X1 X2 a q.g0 0 (ConLecheX86.Model.Store.empty 0), q.rs, q.d, q.ob, q.os⟩, _, _, hd, rfl,
    ⟨rfl, ⟨hfr, hsh, hlen, hrv, hlv, hlo, ⟨hA2, hD2⟩, hR2⟩, hE.1, hE.2.1, atEntry_rmap X1 X2 a q.g0 0 _ hE.2.2.1, atReading_rmap X1 X2 a q 0 _ hE.2.2.2⟩, _, _, hd2, rfl,
    ⟨_, _, hd3, rfl, ⟨_, _, hd4, rfl, hDecl, hV2⟩, hOrd⟩, hMem⟩

/-- **From host to host over supported heaps.** -/
theorem areasJ_transfer [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (Ti : CallArgs → SepProp) (X1 X2 : XHost) (hX1 : FoldHostOK X1 code ro k0 k1 a)
    (hX2 : FoldHostOK X2 code ro k0 k1 a) : SupportedIn (RegionCell code ro k0 k1 a) (@JARec2 X1 Ti a) ⊢ @JARec2 X2 Ti a := by
  rintro _ ⟨⟨h1, h2, hd, rfl, ⟨rfl, hok⟩, h3, h4, hd2, rfl, ⟨⟨h5, h6, hd3, rfl, ⟨h7, h8, hd4, rfl, hF, hT⟩, hr⟩, hA⟩, hE⟩, hs, hm⟩
  have hs3 := supp_union_left (supp_union_right hd hs)
  have hs7 := supp_union_left (supp_union_left hs3)
  have hm3 := (mapped_union_false (mapped_union_false hm).2).1
  have hm7 := (mapped_union_false (mapped_union_false hm3).1).1
  have hF2 := frontOutQ_transfer X1 X2 hX1 hX2 hok _ _ ⟨hF, hs7, hm7⟩
  exact ⟨_, _, hd, rfl, ⟨rfl, hok⟩, _, _, hd2, rfl, ⟨⟨_, _, hd3, rfl, ⟨_, _, hd4, rfl, hF2, hT⟩, hr⟩, hA⟩, hE⟩

/-- **The junction with the areas of every supplier whose parts' junction is `JARec2 Ti`.** -/
theorem hT_areas (Ti : CallArgs → SepProp)
    (S : ∀ (k0 k1 : Nat) [XHost] [HostOf C R] [ConLecheX86.F2.Flush.Tiers.SecondRun], Code C k0 → Code R k1 → PartsF2 C R k0 k1)
    (hS : ∀ (k0 k1 : Nat) (X : XHost) (hH : @HostOf C R X) (hc : @Code X.toHost C k0) (hr : @Code X.toHost R k1) (a : CallArgs),
      @JA ConLecheX86.F2.Flush.Tiers.firstRun X C R k0 k1 (@S k0 k1 X hH ConLecheX86.F2.Flush.Tiers.firstRun hc hr) a = @JARec2 X Ti a) :
    ∀ [Host] (k0 k1 : Nat) (a : CallArgs), HostTransferS C R k0 k1 (JAC S k0 k1) a := by
  intro _ k0 k1 a X1 X2 hX1 _ hX2 hH2
  rintro hh ⟨⟨hH, hc, hr, hJ⟩, hs, hm⟩
  have e := toHost_eq hX1 hX2
  have hJ' : (@JA ConLecheX86.F2.Flush.Tiers.firstRun X1 C R k0 k1 (@S k0 k1 X1 hH ConLecheX86.F2.Flush.Tiers.firstRun hc hr) a).holds hh := hJ
  rw [hS k0 k1 X1 hH hc hr a] at hJ'
  have hJ2 := areasJ_transfer Ti X1 X2 hX1 hX2 hh ⟨hJ', hs, hm⟩
  have hc2 : @Code X2.toHost C k0 := by rw [← e]; exact hc
  have hr2 : @Code X2.toHost R k1 := by rw [← e]; exact hr
  have hJ3 : (@JA ConLecheX86.F2.Flush.Tiers.firstRun X2 C R k0 k1 (@S k0 k1 X2 hH2 ConLecheX86.F2.Flush.Tiers.firstRun hc2 hr2) a).holds hh := by
    rw [hS k0 k1 X2 hH2 hc2 hr2 a]; exact hJ2
  exact ⟨hH2, hc2, hr2, hJ3⟩

end ConLecheX86.F2.Compose.FrPost.AreasSupply

/-! ## The axioms of what this file adds -/
