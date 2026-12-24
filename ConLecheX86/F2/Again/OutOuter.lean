import ConLecheX86.F2.Again.OutSupp
import ConLecheX86.F2.Compose.PinsF2MHsuppPO

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap small)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj supp_memRegion supp_pure)
open ConLecheX86.F2.Compose.PinsM.HsuppPE (supp_word64 supp_word32 supp_words64 supp_words32T supp_emp)
open ConLecheX86.F2.Compose.PinsM.HsuppPO (supp_pure_sep)
open ConLecheX86.F2.Compose.PinsM.Hsx (supp_bytes supp_bytesRO supp_words32)
open ConLecheX86.F2.Model.Layout
open ConLecheX86.F2.Prove.F9.IfaceWhole (St)

namespace ConLecheX86.F2.Again

variable {p : Places}

theorem z_env (L : Nat) : inZero (small L).env 134217728 = true :=
  (congrArg (inZero · 134217728) (rfl : (small L).env = 922746880)).trans (by decide : inZero 922746880 134217728 = true)

theorem z_ib (L : Nat) : inZero (small L).ib 16777216 = true :=
  (congrArg (inZero · 16777216) (rfl : (small L).ib = 7383023616)).trans (by decide : inZero 7383023616 16777216 = true)

/-- **ENV's cells at the entry image.** -/
theorem env_out (L : Nat) : Supp (Kq p) (ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR p.S (ConLecheX86.F2.Compose.FrPost.FrameM.envEntryM (small L) p.S)) := by
  unfold ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR
  dsimp only [ConLecheX86.F2.Compose.FrPost.FrameM.envEntryM]
  refine supp_sepConj (wd 1248 _ (by decide)) <| supp_sepConj (wd 1264 _ (by decide)) <| supp_sepConj (wd 536 _ (by decide)) <| supp_sepConj (wd 544 _ (by decide)) <|
    supp_sepConj (wd 1392 _ (by decide)) <| supp_sepConj (wd 1400 _ (by decide)) <| supp_sepConj (wd 1448 _ (by decide)) <|
    supp_sepConj (ar (small L).env 134217728 _ (z_env L) (by decide) ?_) <| supp_sepConj (ar W_OVL 16777216 _ (by decide) (by decide) ?_) <|
    supp_sepConj (ar W_OVLMAP 16777216 _ (by decide) (by decide) ?_) (ar W_OVLREC 201326592 _ (by decide) (by decide) ?_)
  · simp only [List.length_replicate]
    have : (small L).cEnv = 134217728 := rfl
    lia
  · simp only [List.length_replicate]
    have : C_OVL = 1048576 := rfl
    lia
  · simp only [List.length_replicate]
    have : C_OVLMAP_LOG = 21 := rfl
    rw [this]; decide
  · simp only [List.length_replicate]
    have : C_OVLREC = 201326592 := rfl
    lia

/-- **The knot's words.** -/
theorem knot_out (lim : BitVec 64) (φ : Nat) (e : Bool) : Supp (Kq p) (ConLecheX86.Prove.F7.KnotWords p.S lim φ e) := by
  unfold ConLecheX86.Prove.F7.KnotWords ConLecheX86.Prove.F7.LimitCell ConLecheX86.Prove.F7.FuelCell ConLecheX86.Prove.F7.TowerCell
  exact supp_sepConj (wd 56 _ (by decide)) (supp_sepConj (wd 64 _ (by decide)) (wd 1240 _ (by decide)))

/-- **The capped map's words.** -/
theorem cap_out (g : ConLecheX86.Compose.OuterCap.CapG) : Supp (Kq p) (ConLecheX86.F2.Compose.OuterCap.capWords p.S g) := by
  unfold ConLecheX86.F2.Compose.OuterCap.capWords
  exact supp_sepConj (wd _ _ (by decide)) <| supp_sepConj (wd _ _ (by decide)) <| supp_sepConj (wd _ _ (by decide)) <| supp_sepConj (wd _ _ (by decide)) <|
    supp_sepConj (wd _ _ (by decide)) <| supp_sepConj (wd _ _ (by decide)) <| supp_sepConj (wd _ _ (by decide)) <| supp_sepConj (wd _ _ (by decide)) <|
    supp_sepConj (wd _ _ (by decide)) <| supp_sepConj (wd _ _ (by decide)) <| supp_sepConj (wd _ _ (by decide)) (wd _ _ (by decide))

/-- **The room of the inductives' block.** -/
theorem ib_out [XHost] {L2 : ConLecheX86.Model.Lim2} (L : Nat) (B : BitVec 64) (σ : St L2) :
    Supp (Kq p) (ConLecheX86.F2.Compose.OuterF11M.cells (L2 := L2) (small L) p.S B σ (ConLecheX86.F2.Compose.FrPost.CellsM.ibEntryM (small L) p.S)) := by
  rw [ConLecheX86.F2.Compose.OuterF11M.cells_eq]
  refine supp_pure_sep fun hp => ?_
  have hc : (small L).cIb = 16777216 := rfl
  have hIB : ∀ x b, (x - (p.S + BitVec.ofNat 64 (small L).ib)).toNat < (small L).cIb → Kq p x (.rw b) := by rw [hc]; exact zero_out (z_ib L)
  have hlim : (p.S + BitVec.ofNat 64 ((small L).ib + (small L).cIb)).toNat - (p.S + BitVec.ofNat 64 (small L).ib).toNat = (small L).cIb := hp.1.2.2.2
  unfold ConLecheX86.Prove.F11.IbRoom
  refine supp_sepConj (supp_sepConj (wd 936 _ (by decide)) (supp_sepConj (wd 944 _ (by decide)) (supp_sepConj (wd 952 _ (by decide)) (supp_memRegion _ _ fun x b hx => hIB x b ?_))))
    (supp_memRegion _ _ fun x b hx => ?_)
  · change (x - (p.S + BitVec.ofNat 64 (small L).ib)).toNat < (p.S + BitVec.ofNat 64 ((small L).ib + (small L).cIb)).toNat - (p.S + BitVec.ofNat 64 (small L).ib).toNat at hx
    lia
  · change (x - (p.S + BitVec.ofNat 64 (small L).ib)).toNat < (p.S + BitVec.ofNat 64 (small L).ib).toNat - (p.S + BitVec.ofNat 64 (small L).ib).toNat at hx
    lia

/-! ## The pins' part -/

/-- The pins' cells but STRBUF's bytes. -/
def pinsFixed [XHost] {L2 : ConLecheX86.Model.Lim2} (S : BitVec 64) (σ : St L2) (o : ConLecheX86.Compose.OuterPins.C16.PinsG) : SepProp :=
  ConLecheX86.Prove.Pins.PinWords S o.p σ.pst ∗ (o.p ↦ᵣ ConLecheX86.Prove.Pins.bitsOf σ.pst.buf) ∗ (o.W ↦₆₄* o.recs) ∗ ((o.W + 2097152#64) ↦ₛ o.pb) ∗
    (((S + 840#64) ↦₆₄ o.W) ∗ ConLecheX86.Prove.Pins.ScratchCells o.W o.g.scr ∗ ((S + 864#64) ↦₆₄* o.g.slot) ∗ ((S + 1616#64) ↦₆₄ o.g.sbase) ∗
      ((S + 2176#64) ↦₆₄ BitVec.ofNat 64 o.g.cap) ∗ (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) ∗ ConLecheX86.Prove.PinsC16.PinTabs)

theorem pins_split [XHost] {L2 : ConLecheX86.Model.Lim2} (S B : BitVec 64) (σ : St L2) (o : ConLecheX86.Compose.OuterPins.C16.PinsG) :
    ConLecheX86.F2.Compose.OuterPins.C16.cells S B σ o = ⌜ConLecheX86.F2.Compose.OuterPins.C16.PinsPure σ o⌝ ∗ (pinsFixed S σ o ∗ (o.g.sbase ↦ₛ o.g.sbuf)) := by
  unfold ConLecheX86.F2.Compose.OuterPins.C16.cells ConLecheX86.F2.Compose.OuterPins.C16.PinsMem ConLecheX86.Compose.OuterPins.C16.DumpCellsR pinsFixed
  congr 1
  ac_rfl

/-- **The pins' cells at the entry image**, when the pin data, the reader's class table and the pins' tables lie outside the work region. -/
theorem pins_out [XHost] {L2 : ConLecheX86.Model.Lim2} (σ : St L2) (pins sb : BitVec 64) (sbuf : List (BitVec 8)) (cap : Nat) (hsz : σ.pst.buf.size ≤ 2 ^ 64)
    (hpin : ∀ x : BitVec 64, (x - pins).toNat < σ.pst.buf.size → ¬ InRegion p.W p.L x)
    (hcls : Supp (Kq p) (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes)) (htab : Supp (Kq p) ConLecheX86.Prove.PinsC16.PinTabs) :
    Supp (Kq p) (pinsFixed p.S σ (ConLecheX86.Compose.FrPost.C16.pinsEntry p.S pins sb sbuf cap)) := by
  have hPN : ∀ c len, c + len ≤ 8388608 → ∀ x b, (x - (p.S + 268435456#64 + BitVec.ofNat 64 c)).toNat < len → Kq p x (.rw b) := by
    intro c len h x b hx
    refine zero_out (p := p) (o := 268435456) (n := 8388608) (by decide) x b ?_
    show (x - (p.S + 268435456#64)).toNat < 8388608
    generalize p.S + 268435456#64 = c0 at hx ⊢
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  show Supp _ (ConLecheX86.Prove.Pins.PinWords p.S pins σ.pst ∗ (pins ↦ᵣ ConLecheX86.Prove.Pins.bitsOf σ.pst.buf) ∗ ((p.S + 268435456#64) ↦₆₄* List.replicate 2048 0) ∗
    ((p.S + 268435456#64 + 2097152#64) ↦ₛ List.replicate 4194304 0) ∗
    (((p.S + 840#64) ↦₆₄ (p.S + 268435456#64)) ∗ ConLecheX86.Prove.Pins.ScratchCells (p.S + 268435456#64) ⟨List.replicate 4096 0, List.replicate 131072 0⟩ ∗ ((p.S + 864#64) ↦₆₄* [0, 0]) ∗
      ((p.S + 1616#64) ↦₆₄ sb) ∗ ((p.S + 2176#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) ∗ ConLecheX86.Prove.PinsC16.PinTabs))
  refine supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj (wd 840 _ (by decide)) (supp_sepConj ?_ (supp_sepConj ?_
    (supp_sepConj (wd 1616 _ (by decide)) (supp_sepConj (wd 2176 _ (by decide)) (supp_sepConj hcls htab)))))))))
  · unfold ConLecheX86.Prove.Pins.PinWords
    exact supp_sepConj (wd 1416 _ (by decide)) (supp_sepConj (wd 1424 _ (by decide)) (supp_sepConj (wd 848 _ (by decide)) (wd 856 _ (by decide))))
  · refine supp_bytesRO _ _ (by rw [ConLecheX86.Prove.Pins.bitsOf_length]; exact hsz) fun x b hx => ?_
    rw [ConLecheX86.Prove.Pins.bitsOf_length] at hx
    exact fun h => hpin x hx ((outside1_iff p x).mp h).1
  · exact ar 268435456 8388608 _ (by decide) (by decide) (by simp only [List.length_replicate]; lia)
  · refine supp_bytes _ _ fun x b hx => hPN 2097152 4194304 (by decide) x b ?_
    simp only [List.length_replicate] at hx
    exact hx
  · unfold ConLecheX86.Prove.Pins.ScratchCells
    refine supp_sepConj ?_ ?_
    · refine supp_words32 _ _ (by simp only [List.length_replicate]; lia) fun x b hx => hPN 16384 16384 (by decide) x b ?_
      simp only [List.length_replicate] at hx
      lia
    · refine supp_words64 _ _ (by simp only [List.length_replicate]; lia) fun x b hx => hPN 32768 1048576 (by decide) x b ?_
      simp only [List.length_replicate] at hx
      lia
  · refine supp_words64 _ _ (by simp only [List.length_cons, List.length_nil]; lia) fun x b hx => blk_out (p := p) (o := 864) (n := 16) (by decide) x b ?_
    simp only [List.length_cons, List.length_nil] at hx
    lia

/-! ## DECL, BLOCK, ORDER, the names' handles -/

theorem decl_out (d : ConLecheX86.Prove.F1.Decl.DeclImg) (h1 : p.db = d.db) (h2 : p.dl = 8 * d.dw.length) (h3 : p.bb = d.bb) (h4 : p.bl = 8 * d.bw.length) (h5 : p.dl ≤ 2 ^ 64) (h6 : p.bl ≤ 2 ^ 64) :
    Supp (Kq p) (ConLecheX86.Prove.F1.Decl.DeclCells p.S d) := by
  unfold ConLecheX86.Prove.F1.Decl.DeclCells
  refine supp_sepConj (wd 1080 _ (by decide)) <| supp_sepConj (wd 1088 _ (by decide)) <| supp_sepConj (wd 1096 _ (by decide)) <| supp_sepConj (wd 1112 _ (by decide)) <|
    supp_sepConj (wd 1120 _ (by decide)) <| supp_sepConj (wd 1128 _ (by decide)) <| supp_sepConj ?_ ?_
  · rw [← h1]; exact pt64 (n := p.dl) (by simp) _ h5 (by lia)
  · rw [← h3]; exact pt64 (n := p.bl) (by simp) _ h6 (by lia)

theorem order_out (ob : BitVec 64) (os : List (BitVec 32)) (h1 : p.ob = ob) (h2 : p.ol = 4 * os.length) (h3 : p.ol ≤ 2 ^ 64) :
    Supp (Kq p) (ConLecheX86.Prove.F9.Decl.OrderCells p.S ob os) := by
  unfold ConLecheX86.Prove.F9.Decl.OrderCells
  refine supp_sepConj (wd 1192 _ (by decide)) (supp_sepConj (wd 1200 _ (by decide)) ?_)
  rw [← h1]; exact pt32 (n := p.ol) (by simp) _ h3 (by lia)

theorem hs_out (hs : List (BitVec 32)) (h : p.nh = hs.length) (h2 : 4 * hs.length ≤ 2 ^ 64) : Supp (Kq p) (ConLecheX86.Prove.Store.pointsToWords32 (p.S + 8192#64) hs) :=
  supp_words32 hs _ h2 fun x c hx => part_out (b := p.S + 8192#64) (n := 4 * p.nh) (by simp) x c (by lia)

end ConLecheX86.F2.Again
