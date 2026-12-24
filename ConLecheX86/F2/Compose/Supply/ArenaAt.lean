import ConLecheX86.F2.Compose.Supply.S5LawsAt
import ConLecheX86.F2.Compose.Supply.HclImcMAt
import ConLecheX86.F2.Prove.F9.ClCheckCapRetopAt
import ConLecheX86.F2.Compose.FrPost.FrontEnvE
import ConLecheX86.F2.Compose.PinsF2M
import ConLecheX86.F2.Compose.Supply.S5LawsAtText

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.F2.Compose.ValueM (mapAtOf mapAtOf_M viewsAt)
open ConLecheX86.F2.Prove.F9.ClCheckCap (TierI ArenaI argsZ setUs VTCM topRoom topRoomZ v_inC v_backC xrC)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi armTIAt armTIAt_full armTIAt_small)
open ConLecheX86.F2.Compose.Supply.S5LawsAt
open ConLecheX86.F2.Compose.OuterCap (CapTie CapPureM)
open ConLecheX86.F2.Flush.Tiers (scrBase outUnits)
open ConLecheX86.F2.Prove.F9.IfaceWhole (DG St)

namespace ConLecheX86.F2.Compose.Supply.ArenaAt

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun]

/-- The states and the layouts of the call's interface. -/
abbrev StAt (a : CallArgs) := St ((mapAtOf a).M.lim2 a.b.size)
abbrev DGAt (a : CallArgs) := DG (oAt a)

/-- The second layout differs from the first in the units from the top on alone. -/
def SameAt (a : CallArgs) (σ : StAt a) (g g1 : DGAt a) : Prop :=
  ∃ us1 : List (BitVec 32), g1 = setUs g us1 ∧ us1.length = g.w.img.us.length ∧
    ∀ j, j < σ.rs.store.top → us1.getD j 0 = g.w.img.us.getD j 0

omit [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- The front's store has the parse's room as its capacity. -/
theorem cap_at (a : CallArgs) {σ : StAt a} (h : ∃ b pb rs, (MMi a).I.P.front b pb = .ok (σ, rs)) :
    σ.core.store.cap = (mapAtOf a).M.arenaLimit := by
  obtain ⟨b, pb, rs, hf⟩ := h
  exact ConLecheX86.F2.Prove.F9.ClCheckCap.front_capAt
    (fun _ st => ConLecheX86.F2.Prove.F0.LayoutMap.initAt_store (mapAtOf a).M st _) hf

/-- **`ArenaI` at a call**, for any reading `TI` of the state words that takes the top and the arena's end from the
layout and the small word up to the tie. -/
noncomputable def arenaOf (a : CallArgs) (TI : TierI (MMi a).I)
    (hVT : ∀ S B (σ : StAt a) (g : DGAt a), TI.VT S B σ g = VTCM (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M (mapAtOf a).Lw
      (mapAtOf a).M S B σ g)
    (hP : ∀ S B (σ : StAt a) (g : DGAt a), (TI.tw S B σ g).P = g.w.img.top)
    (hA : ∀ S B (σ : StAt a) (g : DGAt a), (TI.tw S B σ g).A = g.o.2.arenaEnd.toNat)
    (hsm : ∀ S B (σ : StAt a) (g : DGAt a), CapTie (mapAtOf a).M (mapAtOf a).Lw g.o.2 →
      ((TI.tw S B σ g).small = 0 ↔ g.o.2.small = 0#64))
    (hus : ∀ S B (σ : StAt a) (g : DGAt a) us1, TI.tw S B σ (setUs g us1) = TI.tw S B σ g) :
    ArenaI (MMi a).I TI (topRoom (mapAtOf a).M) (roomZAt a) where
  us := fun g : DGAt a => g.w.img.us
  n := (mapAtOf a).M.arenaWords
  Xr := fun S B (σ : StAt a) (g : DGAt a) wt => xrC (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).M S B σ g wt
  Same := SameAt a
  same_live := fun {σ : StAt a} {g g1 : DGAt a} {r} h hl => by
    obtain ⟨us1, rfl, -, hag⟩ := h
    exact ⟨hl.1, hl.2.1, hl.2.2.1, ConLecheX86.F2.Prove.F9.IfaceWhole.StretchW.units _ (fun u hu => hag u hu) hl.2.2.2⟩
  v_in := fun S B (σ : StAt a) (g : DGAt a) hfr => by
    rw [hVT S B σ g]
    refine entails_trans (v_inC (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).M
      (mapAtOf a).is.ok.limit_le S B σ g (cap_at a hfr)) (sepExists_elim (fun wt => ?_))
    refine pure_elim (fun h => ?_)
    refine entails_trans ?_ (sepExists_intro wt)
    refine Entails.pure_right ⟨h.1, fun _ hfit => ?_⟩ (Entails.refl _)
    have hend : g.o.2.arenaEnd.toNat = (mapAtOf a).M.arenaWords := h.2.2.arenaEnd_toNat (mapAtOf a).is.ok.words_le
    rw [hP S B σ g, hA S B σ g, hend] at hfit
    rw [hP S B σ g]
    have hz := ConLecheX86.F2.Flush.Tiers.zoneU_ge
    simp only [scrBase, ConLecheX86.F2.Flush.Tiers.R0CAP16.C_PROMO_Z] at hfit hz
    omega
  v_back := fun S B (σ : StAt a) (g : DGAt a) wt hfr hn hres => by
    refine entails_trans (v_backC (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).M
      S B σ g wt (cap_at a hfr) (fun hC hs => ?_) hn _ (fun hC => ?_)) (sepExists_elim (fun g1 : DGAt a => ?_))
    · have hend : g.o.2.arenaEnd.toNat = (mapAtOf a).M.arenaWords := hC.2.arenaEnd_toNat (mapAtOf a).is.ok.words_le
      rcases hres with h0 | hfit
      · exact absurd ((hsm S B σ g hC.2).1 h0) hs
      · rw [hP S B σ g, hA S B σ g, hend] at hfit
        have hz := ConLecheX86.F2.Flush.Tiers.zoneU_ge
        simp only [scrBase, ConLecheX86.F2.Flush.Tiers.R0CAP16.C_PROMO_Z] at hfit hz
        omega
    · have e := hsm S B σ g hC.2
      unfold outUnits argsZ
      by_cases h0 : g.o.2.small = 0#64
      · rw [ite_eq_left h0, ite_eq_left (e.2 h0)]
      · rw [ite_eq_right h0, ite_eq_right (fun h => h0 (e.1 h))]
        show ((g.w.img.us ++ wt).set (TI.tw S B σ g).P 0#32).set ((TI.tw S B σ g).P + 1) 0#32 = _
        rw [hP S B σ g]
    · refine pure_elim (fun h => ?_)
      refine entails_trans ?_ (sepExists_intro g1)
      refine Entails.pure_right ⟨h, ?_, ?_⟩ ?_
      · obtain ⟨us1, rfl, -, -⟩ := h
        exact hus S B σ g us1
      · obtain ⟨us1, rfl, -, -⟩ := h
        exact fun lo hlo => hlo
      · rw [hVT S B σ g1]
        exact Entails.refl _

/-- The small map's words. -/
noncomputable def arenaCMAt (a : CallArgs) : ArenaI (MMi a).I (tiCMAt a) (topRoom (mapAtOf a).M) (roomZAt a) :=
  arenaOf a (tiCMAt a) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ g _ => ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => congrArg BitVec.toNat h⟩) (fun _ _ _ _ _ => rfl)

/-- The full map's words. -/
noncomputable def arenaFMAt (a : CallArgs) (h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) :
    ArenaI (MMi a).I (tiFMAt a h) (topRoom (mapAtOf a).M) (roomZAt a) :=
  arenaOf a (tiFMAt a h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ g ht => ⟨fun _ => ht.1.trans (ConLecheX86.Compose.OuterCap.smallBit_full h), fun _ => rfl⟩)
    (fun _ _ _ _ _ => rfl)

/-- `ArenaI` at an equal reading of the state words. -/
def castArena {I : ConLecheX86.Prove.F9.Decl.Iface} {TI TI' : TierI I} {Xt : BitVec 64 → BitVec 64 → SepProp}
    {XtO : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp} (e : TI = TI') (A : ArenaI I TI' Xt XtO) :
    ArenaI I TI Xt XtO :=
  e.symm ▸ A

omit [XHost] in
theorem castArena_n {I : ConLecheX86.Prove.F9.Decl.Iface} {TI TI' : TierI I} {Xt : BitVec 64 → BitVec 64 → SepProp}
    {XtO : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp} (e : TI = TI') (A : ArenaI I TI' Xt XtO) :
    (castArena e A).n = A.n := by
  subst e; rfl

omit [XHost] in
theorem castArena_Same {I : ConLecheX86.Prove.F9.Decl.Iface} {TI TI' : TierI I} {Xt : BitVec 64 → BitVec 64 → SepProp}
    {XtO : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp} (e : TI = TI') (A : ArenaI I TI' Xt XtO) :
    (castArena e A).Same = A.Same := by
  subst e; rfl

/-- **The arena's units per call, by arm.** -/
noncomputable def armArenaAt (a : CallArgs) :
    ArenaI (MMi a).I (armTIAt tiCMAt tiAtF a) (topRoom (mapAtOf a).M) (roomZAt a) :=
  if h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw then
    castArena ((armTIAt_full (TIs := tiCMAt) (TIf := tiAtF) h).trans (tiAtF_full h)) (arenaFMAt a h)
  else castArena (armTIAt_small (TIs := tiCMAt) (TIf := tiAtF) h) (arenaCMAt a)

/-- The number of units is the map's, in both arms. -/
theorem armArenaAt_n (a : CallArgs) : (armArenaAt a).n = (mapAtOf a).M.arenaWords := by
  unfold armArenaAt
  split
  · rw [castArena_n]; rfl
  · rw [castArena_n]; rfl

/-- `Same` is `SameAt` in both arms. -/
theorem armArenaAt_Same (a : CallArgs) : (armArenaAt a).Same = SameAt a := by
  unfold armArenaAt
  split
  · rw [castArena_Same]; rfl
  · rw [castArena_Same]; rfl

omit [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- **The front's exit fact at the layout with other units from the top on.** -/
theorem eRec2_same {a : CallArgs} {σ : StAt a} {g g1 : DGAt a} {rs : List ConLecheX86.Model.DeclH}
    (hf : (MMi a).I.P.front a.b a.pb = .ok (σ, rs)) (h : SameAt a σ g g1)
    (hE : ConLecheX86.F2.Compose.PinsM.ERec2 a g) : ConLecheX86.F2.Compose.PinsM.ERec2 a g1 := by
  obtain ⟨us1, rfl, -, hag⟩ := h
  obtain ⟨⟨h1, h2⟩, h3⟩ := hE
  refine ⟨⟨fun hL => ⟨(h1 hL).1, fun σ' rs' hf' => ?_⟩, h2⟩, h3⟩
  have e : σ' = σ := by
    have h0 := hf'.symm.trans hf
    exact congrArg Prod.fst (Except.ok.inj h0)
  subst e
  exact ConLecheX86.Model.Store.FrontPads2.frame ((h1 hL).2 _ rs' hf') rfl hag

omit [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- **The arena's units are writable when the work region is.** -/
theorem arena_wr {a : CallArgs} (h : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (hW : WrOK (Wof a) (Lof a)) :
    WrOK (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (4 * (mapAtOf a).M.arenaWords) := by
  rw [mapAtOf_M h]
  have hM := ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is h
  exact hW.sub _ _ (Nat.le_trans (ConLecheX86.F2.Prove.F9.ClCheckCap.arena_words_endB hM) hM.ok.endB_le)

end ConLecheX86.F2.Compose.Supply.ArenaAt
