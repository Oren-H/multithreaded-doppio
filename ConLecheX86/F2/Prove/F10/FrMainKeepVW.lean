import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Supply.PostFactsT
import ConLecheX86.F2.Prove.F10.FrMainC16T
import ConLecheX86.F2.Prove.F10.TabsGeo
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Prove.F1.PgViewCB

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.F2.Prove.F10.FrMainC16.Keep

open ConLecheX86.F2.Prove.F10.BiInit (BiTabs)
open ConLecheX86.F2.Prove.F1.PgView (RestFam)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec)
open ConLecheX86.F2.Prove.F10.FrMainC16 (Args Out)

/-! ## The stronger views -/

/-- **`F` with `K` added to its keep** (same image type, cells, predicate and access facts). -/
def famWithKeep (F : RestFam) (K : F.Img → F.Img → Prop) (hr : ∀ w, K w w)
    (ht : ∀ {a b c : F.Img}, K a b → K b c → K a c) : RestFam :=
  { F with
    keep := fun a b => F.keep a b ∧ K a b
    keep_refl := fun w => ⟨F.keep_refl w, hr w⟩
    keep_trans := fun h1 h2 => ⟨F.keep_trans h1.1 h2.1, ht h1.2 h2.2⟩ }

/-- The call's ghost at the stronger views: every field as it is. -/
def argsTo {T : BiTabs} {F : RestFam} {H : HoistSpec} (P : T.V.Img → Prop) (K : F.Img → F.Img → Prop)
    (hr : ∀ w, K w w) (ht : ∀ {a b c : F.Img}, K a b → K b c → K a c) (x : Args T F H) :
    Args (tabsWithOk T P) (famWithKeep F K hr ht) H :=
  ⟨⟨x.bi.st, x.bi.img, x.bi.vi, x.bi.hs, x.bi.bt, x.bi.bf, x.bi.ws, x.bi.bs, x.bi.H0, x.bi.fl0, x.bi.g0⟩,
    x.ids, x.wi, x.tb, x.pb, x.hpb, x.inA, x.inB, x.i0, x.o, x.hi, x.pa, x.pl, x.c0, x.d0⟩

/-- The return's ghost back at `T` and `F`: every field as it is. -/
def outFrom {T : BiTabs} {F : RestFam} {H : HoistSpec} (P : T.V.Img → Prop) (K : F.Img → F.Img → Prop)
    (hr : ∀ w, K w w) (ht : ∀ {a b c : F.Img}, K a b → K b c → K a c)
    (g : Out (tabsWithOk T P) (famWithKeep F K hr ht) H) : Out T F H :=
  ⟨g.rN, g.p0, g.p1, g.p2, g.p3, g.img, g.vi, g.ids, g.wi, g.hs, g.ord, g.hi, g.tabs⟩

variable [XHost]

/-! ## The contract with the added conjunct -/

/-- **The twin contract with one conjunct `Q x g` added** beside the twin's pure block (`postFactsJT`); `pre`,
`args`, `acc`, `res`, `ends` are the twin's, by `with`. -/
def frMainCTQ (T : BiTabs) (F : RestFam) (room : ConLecheX86.Model.Parse.Room) (H : HoistSpec)
    (preB : List (BitVec 8)) (HK : H.Img → H.Img → Prop) (Q : Args T F H → Out T F H → Prop) :
    Contract (Args T F H) :=
  { ConLecheX86.F2.Prove.F10.FrMainC16.Twin.frMainCT T F room H preB HK with
    post := fun x t _ => ∃∗ g : Out T F H,
      ⌜ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT room preB HK x g t.regs.r14.toBitVec
          t.regs.r15.toBitVec ∧ Q x g⌝ ∗
        ConLecheX86.F2.Compose.FrPost.PostJ.postCellsJ preB x g t.regs.r14.toBitVec t.regs.r15.toBitVec }

/-- The post of `frMainCTQ`, by `rfl`. -/
theorem frMainCTQ_post_eq (T : BiTabs) (F : RestFam) (room : ConLecheX86.Model.Parse.Room) (H : HoistSpec)
    (preB : List (BitVec 8)) (HK : H.Img → H.Img → Prop) (Q : Args T F H → Out T F H → Prop)
    (x : Args T F H) (t s : MachineData) :
    (frMainCTQ T F room H preB HK Q).post x t s =
      ∃∗ g, ⌜ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT room preB HK x g t.regs.r14.toBitVec
          t.regs.r15.toBitVec ∧ Q x g⌝ ∗
        ConLecheX86.F2.Compose.FrPost.PostJ.postCellsJ preB x g t.regs.r14.toBitVec t.regs.r15.toBitVec :=
  rfl

/-- **`frMainCTQ`'s post entails the twin's**: the added conjunct is dropped. -/
theorem frMainCTQ_post_le {T : BiTabs} {F : RestFam} {room : ConLecheX86.Model.Parse.Room} {H : HoistSpec}
    {preB : List (BitVec 8)} {HK : H.Img → H.Img → Prop} {Q : Args T F H → Out T F H → Prop}
    (x : Args T F H) (t s : MachineData) :
    (frMainCTQ T F room H preB HK Q).post x t s ⊢
      (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.frMainCT T F room H preB HK).post x t s := by
  rw [ConLecheX86.F2.Compose.Supply.PostFactsT.frMainCT_post_eq, frMainCTQ_post_eq]
  refine sepExists_elim (fun g => ?_)
  refine pure_elim (fun hA => ?_)
  refine entails_trans ?_ (sepExists_intro g)
  exact pure_intro hA.1

/-- **`frMainCTQ` met gives the twin met**, so a supplier built on `frMainCT` takes the stronger contract
unchanged. -/
theorem meets_twin_of_Q {T : BiTabs} {F : RestFam} {room : ConLecheX86.Model.Parse.Room} {H : HoistSpec}
    {preB : List (BitVec 8)} {HK : H.Img → H.Img → Prop} {Q : Args T F H → Out T F H → Prop} {d : Nat}
    {e : Int64} (h : (frMainCTQ T F room H preB HK Q).Meets d e) :
    (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.frMainCT T F room H preB HK).Meets d e := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R ha hac _hm
  refine ⟨y, emp, ?_, ha, hac, ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]
    exact entails_refl _
  · intro s
    rw [sepConj_emp]
    exact frMainCTQ_post_le y t.noMem s

/-! ## The transport -/

/-- **The twin's pure block at the stronger views gives the block at `T`, `F` and the two added facts**:
the ninth conjunct `(frV T').ok` is `T.V.ok ∧ P` and the rest; the seventeenth `F'.keep` is `F.keep ∧ K`. -/
theorem facts_conv {T : BiTabs} {F : RestFam} {H : HoistSpec} {room : ConLecheX86.Model.Parse.Room}
    {preB : List (BitVec 8)} {HK : H.Img → H.Img → Prop} (P : T.V.Img → Prop) (K : F.Img → F.Img → Prop)
    (hr : ∀ w, K w w) (ht : ∀ {a b c : F.Img}, K a b → K b c → K a c) (x : Args T F H)
    (g : Out (tabsWithOk T P) (famWithKeep F K hr ht) H) (S B : BitVec 64)
    (h : ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT room preB HK (argsTo P K hr ht x) g S B) :
    ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT room preB HK x (outFrom P K hr ht g) S B ∧
      P g.vi ∧ K x.wi g.wi := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨⟨h9a, h9p⟩, h9b⟩, h10, h11, h12, h13, h14, h15, h16, ⟨h17a, h17k⟩,
    h18, h19, h20, h21⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨h9a, h9b⟩, h10, h11, h12, h13, h14, h15, h16, h17a, h18, h19, h20,
    h21⟩, h9p, h17k⟩

/-- **The post at the stronger views entails `frMainCTQ`'s** with the two keeps, at a call whose view
image is the `i0` of the stronger view. -/
theorem post_conv {T : BiTabs} {F : RestFam} {H : HoistSpec} {room : ConLecheX86.Model.Parse.Room}
    {preB : List (BitVec 8)} {HK : H.Img → H.Img → Prop} (P : T.V.Img → T.V.Img → Prop)
    (K : F.Img → F.Img → Prop) (hr : ∀ w, K w w) (ht : ∀ {a b c : F.Img}, K a b → K b c → K a c)
    (i0 : T.V.Img) (x : Args T F H) (hvi : x.bi.vi = i0) (t s : MachineData) :
    (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.frMainCT (tabsWithOk T (P i0)) (famWithKeep F K hr ht) room H preB
        HK).post (argsTo (P i0) K hr ht x) t s ⊢
      (frMainCTQ T F room H preB HK (fun x g => P x.bi.vi g.vi ∧ K x.wi g.wi)).post x t s := by
  rw [ConLecheX86.F2.Compose.Supply.PostFactsT.frMainCT_post_eq, frMainCTQ_post_eq]
  refine sepExists_elim (fun g => ?_)
  refine pure_elim (fun hA => ?_)
  obtain ⟨hF, hp, hk⟩ := facts_conv (P i0) K hr ht x g _ _ hA
  refine entails_trans ?_ (sepExists_intro (outFrom (P i0) K hr ht g))
  exact pure_intro ⟨hF, hvi ▸ hp, hk⟩

/-- **The transport**: the twin contract met at the stronger views, for every `i0`, gives `frMainCTQ` at
`T`, `F` with the two keeps `P x.bi.vi g.vi` and `K x.wi g.wi`. -/
theorem meets_keep {T : BiTabs} {F : RestFam} {room : ConLecheX86.Model.Parse.Room} {H : HoistSpec}
    {preB : List (BitVec 8)} {HK : H.Img → H.Img → Prop} {d : Nat} {e : Int64}
    (P : T.V.Img → T.V.Img → Prop) (hP : ∀ v, P v v)
    (K : F.Img → F.Img → Prop) (hr : ∀ w, K w w) (ht : ∀ {a b c : F.Img}, K a b → K b c → K a c)
    (h : ∀ i0, (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.frMainCT (tabsWithOk T (P i0)) (famWithKeep F K hr ht)
      room H preB HK).Meets d e) :
    (frMainCTQ T F room H preB HK (fun x g => P x.bi.vi g.vi ∧ K x.wi g.wi)).Meets d e := by
  intro y R ra t hcall hargs hacc hstk
  let c2 : Contract (Args T F H) :=
    { frMainCTQ T F room H preB HK (fun x g => P x.bi.vi g.vi ∧ K x.wi g.wi) with
      args := fun y' t' =>
        (frMainCTQ T F room H preB HK (fun x g => P x.bi.vi g.vi ∧ K x.wi g.wi)).args y' t' ∧ y'.bi.vi = y.bi.vi }
  have hc2 : c2.Meets d e := by
    refine Contract.Meets.refine (h y.bi.vi) ?_
    intro y' t' _m _R ha hac _hm
    obtain ⟨⟨hok, hbf, hids, hdo, hF, hpl, hil, hor, hbk, hne⟩, hvi⟩ := ha
    obtain ⟨hso, hv, hrest⟩ := hok
    have hp : P y.bi.vi y'.bi.vi := by rw [hvi]; exact hP _
    refine ⟨argsTo (P y.bi.vi) K hr ht y', emp, ?_, ?_, hac, ?_, fun _ h => h, fun _ _ h => h⟩
    · rw [sepConj_emp]
      exact entails_refl _
    · exact ⟨⟨hso, ⟨hv, hp⟩, hrest⟩, hbf, hids, hdo, hF, hpl, hil,
        ⟨hor.1, hor.2.1, fun w hw => hor.2.2 w hw.1⟩, fun w hw => hbk w hw.1, hne⟩
    · intro s
      rw [sepConj_emp]
      exact post_conv P K hr ht y.bi.vi y' hvi t'.noMem s
  exact hc2 y R ra t hcall ⟨hargs, rfl⟩ hacc hstk

/-! ## The V side at `frontT M`: the bvar table's base, T_GEN's base and log size -/

/-- **The three equalities of part h3**, out of the V keep. -/
theorem keepV_parts {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap}
    {a b : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img} (h : geoP M a b) :
    b.1.bv.base = a.1.bv.base ∧ b.1.gen.base = a.1.gen.base ∧ b.1.gen.lg = a.1.gen.lg :=
  h

theorem fr_main_meetsK {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {F : RestFam}
    {room : ConLecheX86.Model.Parse.Room} {H : HoistSpec} {HK : H.Img → H.Img → Prop} {preB : List (BitVec 8)}
    (K : F.Img → F.Img → Prop) (hr : ∀ w, K w w) (ht : ∀ {a b c : F.Img}, K a b → K b c → K a c)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.fr_main k) {D dr dp dq : Nat} (hD : D + 16 < 2 ^ 64)
    (h48 : 48 ≤ D) (hdr : dr ≤ D) (hdp : dp ≤ D) (hdq : dq ≤ D)
    (hbi : ∀ i0 lr, (ConLecheX86.F2.Prove.F10.BiInit.biInitLitC
      (tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M) (geoP M i0)) lr).Meets 48
        (Kraken.Labels.label! "bi_init"))
    (hrs : ∀ i0, (ConLecheX86.F2.Compose.Supply.ResetTwin.frResetTC
      (ConLecheX86.F2.Prove.F10.FrMainC16.frV
        (tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M) (geoP M i0)))).Meets dr
        (Kraken.Labels.label! "fr_reset_ids"))
    (hpa : ∀ i0 pre, (ConLecheX86.F2.Prove.F1.PsLines2.withRd (ConLecheX86.F2.Prove.Twin.frParseCT
      (ConLecheX86.F2.Prove.F10.FrMainC16.frV
        (tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M) (geoP M i0)))
      ((famWithKeep F K hr ht).view pre) room)).Meets dp (Kraken.Labels.label! "fr_parse"))
    (hrn : ∀ i0 pre, (ConLecheX86.F2.Prove.F1.PsLines2.withRd (ConLecheX86.F2.Prove.F1.Rn.rnFrontCT
      (ConLecheX86.F2.Prove.F10.FrMainC16.frV
        (tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M) (geoP M i0)))
      ((famWithKeep F K hr ht).view pre) room)).Meets dp (Kraken.Labels.label! "rn_front"))
    (hpp : (ConLecheX86.F2.Prove.F10.PrepTwinC16.prPrepCK H HK).Meets dq (Kraken.Labels.label! "pr_prepare"))
    (hpn : ConLecheX86.Prove.Pins.Init.initC.Meets 0 (Kraken.Labels.label! "pn_init"))
    (hstream : ConLecheX86.F2.Prove.F10.FrMainC16.StreamOK room)
    (hstreamI : ConLecheX86.F2.Prove.F10.FrMainC16.StreamInOK room)
    (hrestart : ConLecheX86.F2.Prove.F10.FrMainC16.FRestart F) :
    (frMainCTQ (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M) F room H preB HK
      (fun x g => geoP M x.bi.vi g.vi ∧ K x.wi g.wi)).Meets (D + 16) (Kraken.Labels.label! "fr_main") :=
  meets_keep (geoP M) (geoP_refl M) K hr ht (fun i0 =>
    ConLecheX86.F2.Prove.F10.FrMainC16.Twin.fr_main_meets' hk hD h48 hdr hdp hdq (hbi i0) (hrs i0) (hpa i0) (hrn i0) hpp
      hpn hstream hstreamI hrestart)

/-- **`fr_main`'s twin contract at B's views with both keeps**: the view's places (`geoP`) and the line family's
three bases. -/
def frMainCTVW (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (cap : Nat) (room : ConLecheX86.Model.Parse.Room)
    (H : HoistSpec) (preB : List (BitVec 8)) (HK : H.Img → H.Img → Prop) :
    Contract (Args (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M) (ConLecheX86.F2.Prove.F1.PgView.lineFc cap) H) :=
  frMainCTQ (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M) (ConLecheX86.F2.Prove.F1.PgView.lineFc cap) room H preB
    HK (fun x g => geoP M x.bi.vi g.vi ∧ ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.BaseKeep x.wi g.wi)

theorem keepsVW_parts {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {cap : Nat}
    {room : ConLecheX86.Model.Parse.Room} {H : HoistSpec} {preB : List (BitVec 8)} {HK : H.Img → H.Img → Prop}
    {x : Args (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M) (ConLecheX86.F2.Prove.F1.PgView.lineFc cap) H}
    {g : Out (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M) (ConLecheX86.F2.Prove.F1.PgView.lineFc cap) H}
    {S B : BitVec 64}
    (h : ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT room preB HK x g S B ∧
      (geoP M x.bi.vi g.vi ∧ ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.BaseKeep x.wi g.wi)) :
    (g.vi.1.bv.base = x.bi.vi.1.bv.base ∧ g.vi.1.gen.base = x.bi.vi.1.gen.base ∧
        g.vi.1.gen.lg = x.bi.vi.1.gen.lg) ∧
      ((g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.db = (x.wi : ConLecheX86.Prove.F1.PgView.LImg).d.db ∧
        (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.bb = (x.wi : ConLecheX86.Prove.F1.PgView.LImg).d.bb ∧
        (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase = (x.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase) :=
  ⟨keepV_parts h.2.1, h.2.2⟩

theorem fr_main_meetsVW {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {cap : Nat}
    {room : ConLecheX86.Model.Parse.Room} {H : HoistSpec} {HK : H.Img → H.Img → Prop} {preB : List (BitVec 8)}
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.fr_main k) {D dr dp dq : Nat} (hD : D + 16 < 2 ^ 64)
    (h48 : 48 ≤ D) (hdr : dr ≤ D) (hdp : dp ≤ D) (hdq : dq ≤ D)
    (hbi : ∀ i0 lr, (ConLecheX86.F2.Prove.F10.BiInit.biInitLitC
      (tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M) (geoP M i0)) lr).Meets 48
        (Kraken.Labels.label! "bi_init"))
    (hrs : ∀ i0, (ConLecheX86.F2.Compose.Supply.ResetTwin.frResetTC
      (ConLecheX86.F2.Prove.F10.FrMainC16.frV
        (tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M) (geoP M i0)))).Meets dr
        (Kraken.Labels.label! "fr_reset_ids"))
    (hpa : ∀ i0 pre, (ConLecheX86.F2.Prove.F1.PsLines2.withRd (ConLecheX86.F2.Prove.Twin.frParseCT
      (ConLecheX86.F2.Prove.F10.FrMainC16.frV
        (tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M) (geoP M i0)))
      ((ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.lineFcB cap).view pre) room)).Meets dp
        (Kraken.Labels.label! "fr_parse"))
    (hrn : ∀ i0 pre, (ConLecheX86.F2.Prove.F1.PsLines2.withRd (ConLecheX86.F2.Prove.F1.Rn.rnFrontCT
      (ConLecheX86.F2.Prove.F10.FrMainC16.frV
        (tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M) (geoP M i0)))
      ((ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.lineFcB cap).view pre) room)).Meets dp
        (Kraken.Labels.label! "rn_front"))
    (hpp : (ConLecheX86.F2.Prove.F10.PrepTwinC16.prPrepCK H HK).Meets dq (Kraken.Labels.label! "pr_prepare"))
    (hpn : ConLecheX86.Prove.Pins.Init.initC.Meets 0 (Kraken.Labels.label! "pn_init"))
    (hstream : ConLecheX86.F2.Prove.F10.FrMainC16.StreamOK room)
    (hstreamI : ConLecheX86.F2.Prove.F10.FrMainC16.StreamInOK room) :
    (frMainCTVW M cap room H preB HK).Meets (D + 16) (Kraken.Labels.label! "fr_main") :=
  fr_main_meetsK (M := M) (F := ConLecheX86.F2.Prove.F1.PgView.lineFc cap) (room := room) (H := H) (HK := HK)
    (preB := preB) ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.BaseKeep
    ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.BaseKeep.refl
    (fun h1 h2 => ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.BaseKeep.trans h1 h2) hk hD h48 hdr hdp hdq hbi hrs hpa hrn
    hpp hpn hstream hstreamI (fun _ _ _ h1 h2 => ConLecheX86.F2.Prove.F1.PgView.lineFc_restart h1 h2)

end ConLecheX86.F2.Prove.F10.FrMainC16.Keep
