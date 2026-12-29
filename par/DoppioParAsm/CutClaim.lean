import DoppioParAsm.CutFold

/-!
# What an exit 0 means in con-leche's words

`RangeEndI` at the release's interface is the worker's claim about the file (`RangeClaim`, `par/DoppioParModel/Worker.lean`), and
the claim for a range is the claim for every range inside it. So it does not matter whether the exit 0 comes from the first try,
which starts at `lo`, or from a later one, which starts at 0.
-/

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLawsR GrowsW)
open ConLecheX86.F2.Prove.F9.IfaceWholeAt (ifaceWholeAtR ifaceWholeMapAtR initOf)
open ConLecheX86.F2.Prove.F9.AcceptTAtAt (viewsM3RAt linksM3RAt FlushKeepFAt flushKeep_at)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace Doppio.Par

/-- **A claim for a range is the claim for a range inside it.** -/
theorem RangeClaim.mono {preB b pb : ByteArray} {lo lo' hi hi' : Nat} (h : RangeClaim preB b pb lo' hi') (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    RangeClaim preB b pb lo hi := by
  intro hs
  obtain ⟨r1, r, h1, h2, h3⟩ := h hs
  exact ⟨r1, r, h1, h2, fun k hk ho => h3 k hk ⟨Nat.le_trans hl ho.1, Nat.lt_of_lt_of_le ho.2 hh⟩⟩

/-- A claim about the first `n` records is a claim about the whole list, for places below `n`. -/
theorem workerClaim_of_take {pins : List NatOpPinSet} {J : Env → Prop} {ds : List Declaration} {n : Nat} {own : Nat → Prop}
    (h : WorkerClaimJ pins J (ds.take n) own) (hn : ∀ k, own k → k < n) : WorkerClaimJ pins J ds own := by
  intro k hk ho hp
  have hkn := hn k ho
  have ht : ∀ i, i ≤ k → (ds.take n).take i = ds.take i := fun i hi => by rw [List.take_take, Nat.min_eq_left (by omega)]
  have he : ∀ i, i ≤ k → envAt (ds.take n) i = envAt ds i := fun i hi => by unfold envAt; rw [ht i hi]
  obtain ⟨E', h1, h2⟩ := h k (by rw [List.length_take]; omega) ho ⟨by rw [ht k (Nat.le_refl k), he k (Nat.le_refl k)]; exact hp.run, fun i hi => by rw [he i hi]; exact hp.envs i hi⟩
  rw [he k (Nat.le_refl k), List.getElem_take] at h1
  exact ⟨E', h1, h2⟩

section
variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {L2 : Lim2} {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} {M : LMap} {O : Outer L2} {L : IfaceWholeLawsR L2 rd room cap preB}
  {init : Nat → Store → (knotCoreF2 L2 (knotBodiesF2 L2)).CS}

/-- **An exit 0 is the worker's claim**, at the release's interface: `workerFold_claim` with what the walk through the
instructions knows. `tier` and `Ok` are the release's two cases (`armTierAt`, `armOkAt` in
`ConLecheX86/F2/Compose/Supply/HclImcMAt.lean`): the small map, where `cap_tiers` moves the arena's top, and the full map, where it
changes nothing. -/
theorem rangeEnd_claim (hrd : ConLecheX86.Link.Renum.ReaderLinks rd) (h1 : 1 ≤ cap) (h2 : cap ≤ 2 ^ 32) (hW : M.arenaWords ≤ 2 ^ 32)
    (hinitS : ∀ n st, (knotCoreF2 L2 (knotBodiesF2 L2)).store (init n st) = st)
    (hinit : InitOK (knotCoreF2 L2 (knotBodiesF2 L2)) (KOKB false) init)
    (F : ConLecheX86.Prove.F9.Flush.FlushI (ifaceWholeAtR M O L init)) (hK : FlushKeepFAt M O L init F)
    (hLs : LiveStep (ifaceWholeAtR M O L init).P (recordM3R L2) (ifaceWholeAtR M O L init).Grows F.LiveF)
    {tier : (ifaceWholeAtR M O L init).P.St → (ifaceWholeAtR M O L init).P.St} {Ok : (ifaceWholeAtR M O L init).P.St → Prop}
    (hT : (tier = ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords ∧
        ∀ σ, Ok σ → ConLecheX86.F2.Flush.Tiers.scrBase (σ : St L2).core.store.top ≤ M.arenaWords) ∨ tier = fun σ => σ)
    {b pb : ByteArray} {lo hi : Nat} (h : RangeEndI (ifaceWholeAtR M O L init) F tier Ok (recordM3R L2) b pb lo hi) : RangeClaim preB b pb lo hi := by
  intro hs
  obtain ⟨σ, rs, g0, σn, gn, hfront, hok, hlive, hfold⟩ := h
  obtain ⟨r1, r, hpre, hparse, hprep, hpins⟩ := ConLecheX86.Hand.Own.OwnF2.ownFrontM3RAt L2 hrd h1 h2 hinitS hfront
  have hL := linksM3RAt L2 hrd (room := room) (preB := preB) h1 h2 hinitS hinit
  obtain ⟨hI, henv, hrs, -⟩ := hL.front hfront
  have hkeep : (viewsM3RAt L2 rd room cap preB init).Inv (tier σ) ∧
      (viewsM3RAt L2 rd room cap preB init).envOf (tier σ) = (viewsM3RAt L2 rd room cap preB init).envOf σ ∧
      (viewsM3RAt L2 rd room cap preB init).pinsOf (tier σ) = (viewsM3RAt L2 rd room cap preB init).pinsOf σ ∧
      ∀ y, (viewsM3RAt L2 rd room cap preB init).declOf (tier σ) y = (viewsM3RAt L2 rd room cap preB init).declOf σ y := by
    rcases hT with ⟨rfl, hsc⟩ | rfl
    · obtain ⟨a, b, c⟩ := ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt_keep hW (hsc σ hok) hI
      exact ⟨a, b, rfl, c⟩
    · exact ⟨hI, rfl, rfl, fun _ => rfl⟩
  obtain ⟨hIt, henvt, hpt, hdec⟩ := hkeep
  rw [← show (rs.take hi).take hi = rs.take hi by rw [List.take_take, Nat.min_self]] at hfold
  have hclaim := rangeFold_claim (V := viewsM3RAt L2 rd room cap preB init) hL
    (recordLawM3RAt L2 hrd h1 h2 hinitS hinit) hLs
    (fun σ g σ' g' hI hfl =>
      let k := flushKeep_at hK σ g σ' g' hI hfl
      ⟨k.inv, k.env, k.pins, k.recs⟩)
    hfold hIt (hpt.symm ▸ hpins.symm ▸ hs) (henvt.trans henv)
    (fun x hx => ⟨hlive x hx, (F.liveF_live _ g0 x (hlive x hx)).1⟩)
  have hmap : (rs.take hi).map ((viewsM3RAt L2 rd room cap preB init).declOf (tier σ)) =
      (rs.map ((viewsM3RAt L2 rd room cap preB init).declOf σ)).take hi :=
    (List.map_congr_left fun y _ => hdec y).trans List.map_take
  rw [hmap, hpt] at hclaim
  refine ⟨r1, r, hpre, hparse, ?_⟩
  rw [← hprep, ← hpins]
  exact workerClaim_of_take hclaim fun k hk => hk.2

end

end Doppio.Par

#print axioms Doppio.Par.rangeEnd_claim
