import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.PinsF2MHsuppSplit
import ConLecheX86.F2.Compose.PinsF2MHostTie
import ConLecheX86.Prove.F0.LayoutFactsM

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk Code)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK Lof)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj supp_pure supp_pt64 supp_memRegion toNat_eq_add_sub inBlock_S)
open ConLecheX86.F2.Compose.PinsM.Keep (RgKw)
open ConLecheX86.F2.Compose.PinsM.Hsx (supp_bytes supp_bytesRO supp_words32)
open ConLecheX86.F2.Compose.PinsM.Areas (area_rgKw)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Prove.F0.LayoutMap (areas fixedAreas)

namespace ConLecheX86.F2.Compose.PinsM.HsuppPO

/-! ## 1. Tools: the empty part, a pure fact beside a part, 64-bit word lists -/

/-- The empty part is supported. -/
theorem supp_emp {Q : BitVec 64 → HeapCell → Prop} : Supp Q SepProp.emp :=
  supp_bytes (Q := Q) 0#64 ([] : List (BitVec 8)) (fun _ _ hx => absurd hx (Nat.not_lt_zero _))

/-- A pure fact beside a part: the part's support may use the fact. -/
theorem supp_pure_sep {Q : BitVec 64 → HeapCell → Prop} {φ : Prop} {A : SepProp} (h : φ → Supp Q A) :
    Supp Q (⌜φ⌝ ∗ A) := by
  intro hh hp
  have hφ : φ := by
    obtain ⟨_, _, _, _, ⟨_, hφ⟩, _⟩ := hp
    exact hφ
  exact supp_sepConj (supp_pure φ) (h hφ) hh hp

/-- The step of `supp_words64`'s induction, over atoms. -/
theorem words64_step (x p : BitVec 64) (n : Nat) (_hn : 8 * (n + 1) ≤ 2 ^ 64)
    (hx : (x - (p + 8#64)).toNat < 8 * n) : (x - p).toNat < 8 * (n + 1) := by
  bv_omega

/-- The head of `supp_words64`'s induction, over atoms. -/
theorem words64_head (p : BitVec 64) (n j : Nat) (hj : j < 8) :
    (p + BitVec.ofNat 64 j - p).toNat < 8 * (n + 1) := by
  bv_omega

/-- **A 64-bit word list's support**. -/
theorem supp_words64 {Q : BitVec 64 → HeapCell → Prop} :
    ∀ (ws : List (BitVec 64)) (p : BitVec 64), 8 * ws.length ≤ 2 ^ 64 →
      (∀ x b, (x - p).toNat < 8 * ws.length → Q x (.rw b)) → Supp Q (p ↦₆₄* ws)
  | [], p, _, _ => by
    show Supp Q (p ↦ₛ [])
    exact supp_bytes p [] (fun _ _ hx => absurd hx (Nat.not_lt_zero _))
  | w :: ws, p, hl, hq => by
    show Supp Q ((p ↦₆₄ w) ∗ (p + 8#64) ↦₆₄* ws)
    refine supp_sepConj (supp_pt64 _ _ fun j hj b => hq _ b ?_)
      (supp_words64 ws (p + 8#64) (by simp at hl; omega) fun x b hx =>
        hq x b (words64_step x p ws.length (by simpa using hl) hx))
    simpa using words64_head p ws.length j hj

/-! ## 2. Where the cells lie: the state block's words, the map's areas -/

/-- **A range of the state block apart from the two `Fixed` words is in `RgKw`**: bytes
`[S + o, S + o + n)` with `o + n ≤ 4096` and the range below 520, between 528 and 1408, or from 1416 on. -/
theorem sblk_rgKw [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hB : BootOK a) (o n : Nat)
    (hon : o + n ≤ 4096) (hap : o + n ≤ 520 ∨ (528 ≤ o ∧ o + n ≤ 1408) ∨ 1416 ≤ o) :
    ∀ x b, (x - (Wof a + BitVec.ofNat 64 o)).toNat < n → RgKw code ro k0 k1 a x (.rw b) := by
  intro x b hx
  have hx2 : x.toNat = ((Wof a).toNat + (o + (x - (Wof a + BitVec.ofNat 64 o)).toNat)) % 2 ^ 64 := by
    bv_omega
  refine ⟨inBlock_S hB x _ (by omega) hx2, ?_⟩
  show 8 ≤ (x - (Wof a + 1408#64)).toNat ∧ 8 ≤ (x - (Wof a + 520#64)).toNat
  rcases hap with h | ⟨h1, h2⟩ | h <;> constructor <;> bv_omega

/-- A word of the state block apart from the two `Fixed` words is in `RgKw`. -/
theorem word_rgKw2 [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hB : BootOK a) (o : Nat)
    (hon : o + 8 ≤ 4096) (hap : o + 8 ≤ 520 ∨ (528 ≤ o ∧ o + 8 ≤ 1408) ∨ 1416 ≤ o) :
    ∀ j, j < 8 → ∀ b, RgKw code ro k0 k1 a (Wof a + BitVec.ofNat 64 o + BitVec.ofNat 64 j) (.rw b) :=
  fun j hj b => sblk_rgKw hB o 8 hon hap _ b (by bv_omega)

/-- The places of the map that the outer part names start above the state block, and the side tables' log
bounds. -/
theorem map_facts {a : CallArgs} (h : ElOK a) :
    4096 ≤ (mapOf a).strbuf ∧ 4096 ≤ (mapOf a).ib ∧ 4096 ≤ (mapOf a).inst ∧
      ConLecheX86.Model.Layout.C_SIDE_MINLOG ≤ (mapOf a).sideMaxLog ∧ 16 * 2 ^ (mapOf a).sideMaxLog ≤ 2 ^ 64 := by
  rcases mapOf_is h with ⟨hf, -⟩ | ⟨hs, -, -⟩
  · rw [hf]; decide
  · rw [hs]; simp only [ConLecheX86.F2.Prove.F0.LayoutMap.small] <;> decide

/-- **PN's area** `(W_PN, C_PN)` is in `RgKw`. -/
theorem pn_rgKw [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    (hok : ElOK a) (hB : BootOK a) (hS : SliceOk a.work a.wlen) :
    ∀ x b, (x - (Wof a + 268435456#64)).toNat < 8388608 → RgKw code ro k0 k1 a x (.rw b) :=
  area_rgKw hok hB hS ConLecheX86.F2.Model.Layout.W_PN ConLecheX86.F2.Model.Layout.C_PN (by decide)
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])

/-- A piece `[c, c + len)` of PN's area is in `RgKw`. -/
theorem pn_sub [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    (hok : ElOK a) (hB : BootOK a) (hS : SliceOk a.work a.wlen) (c len : Nat) (hcl : c + len ≤ 8388608) :
    ∀ x b, (x - (Wof a + 268435456#64 + BitVec.ofNat 64 c)).toNat < len → RgKw code ro k0 k1 a x (.rw b) :=
  fun x b hx => pn_rgKw hok hB hS x b (by bv_omega)

/-! ## 3. h7: the knot words -/

/-- **h7: the knot words lie in the call's region**, for every limit, fuel and tower value. -/
theorem supp_knot [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hB : BootOK a) (lim : BitVec 64)
    (φ : Nat) (e : Bool) : Supp (RgKw code ro k0 k1 a) (ConLecheX86.Prove.F7.KnotWords (Wof a) lim φ e) := by
  unfold ConLecheX86.Prove.F7.KnotWords ConLecheX86.Prove.F7.LimitCell ConLecheX86.Prove.F7.FuelCell
    ConLecheX86.Prove.F7.TowerCell
  exact supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB 56 (by decide) (by decide)))
    (supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB 64 (by decide) (by decide)))
      (supp_pt64 _ _ (word_rgKw2 hB 1240 (by decide) (by decide))))

/-! ## 4. h8, the pins' part -/

theorem supp_dumpR [XHost] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    (hok : ElOK a) (hB : BootOK a) (hS : SliceOk a.work a.wlen)
    (sb : BitVec 64) (sbuf : List (BitVec 8)) (cap : Nat) (hsl : sbuf.length = cap)
    (hstr : ∀ x b, (x - sb).toNat < cap → RgKw code ro k0 k1 a x (.rw b))
    (hcls : Supp (RgKw code ro k0 k1 a) (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes))
    (htabs : Supp (RgKw code ro k0 k1 a) ConLecheX86.Prove.PinsC16.PinTabs) :
    Supp (RgKw code ro k0 k1 a) (ConLecheX86.Compose.OuterPins.C16.DumpCellsR (Wof a) (Wof a + 268435456#64)
      ⟨⟨List.replicate 4096 0, List.replicate 131072 0⟩, [0, 0], sb, sbuf, 0, cap⟩) := by
  unfold ConLecheX86.Compose.OuterPins.C16.DumpCellsR ConLecheX86.Prove.Pins.ScratchCells
  refine supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB 840 (by decide) (by decide))) ?_
  refine supp_sepConj (supp_sepConj ?_ ?_) ?_
  · refine supp_words32 _ _ (by simp only [List.length_replicate]; omega) fun x b hx => pn_sub hok hB hS 16384 16384 (by decide) x b ?_
    simp only [List.length_replicate] at hx
    omega
  · refine supp_words64 _ _ (by simp only [List.length_replicate]; omega) fun x b hx => pn_sub hok hB hS 32768 1048576 (by decide) x b ?_
    simp only [List.length_replicate] at hx
    omega
  refine supp_sepConj (supp_words64 _ _ (by simp only [List.length_cons, List.length_nil]; omega) fun x b hx =>
    sblk_rgKw hB 864 16 (by decide) (by decide) x b (by
      simp only [List.length_cons, List.length_nil] at hx
      omega)) ?_
  refine supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB 1616 (by decide) (by decide))) ?_
  refine supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB 2176 (by decide) (by decide))) ?_
  refine supp_sepConj (supp_bytes _ _ fun x b hx => hstr x b (lt_of_lt_of_eq hx hsl)) ?_
  exact supp_sepConj hcls htabs

theorem supp_pins [XHost] {L2 : ConLecheX86.Model.Lim2} {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    (hok : ElOK a) (hB : BootOK a) (hS : SliceOk a.work a.wlen) (hpb : a.pb.size < 2 ^ 64)
    (B : BitVec 64) (σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2) (hbuf : σ.pst.buf = a.pb)
    (sb : BitVec 64) (sbuf : List (BitVec 8)) (cap : Nat)
    (hstr : ∀ x b, (x - sb).toNat < cap → RgKw code ro k0 k1 a x (.rw b))
    (hcls : Supp (RgKw code ro k0 k1 a) (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes))
    (htabs : Supp (RgKw code ro k0 k1 a) ConLecheX86.Prove.PinsC16.PinTabs) :
    Supp (RgKw code ro k0 k1 a) (ConLecheX86.F2.Compose.OuterPins.C16.cells (L2 := L2) (Wof a) B σ
      (ConLecheX86.Compose.FrPost.C16.pinsEntry (Wof a) a.pins sb sbuf cap)) := by
  show Supp _ (⌜_⌝ ∗ (ConLecheX86.Prove.Pins.PinWords (Wof a) a.pins σ.pst ∗
    (a.pins ↦ᵣ ConLecheX86.Prove.Pins.bitsOf σ.pst.buf) ∗
    ((Wof a + 268435456#64) ↦₆₄* List.replicate 2048 0) ∗
    ((Wof a + 268435456#64 + 2097152#64) ↦ₛ List.replicate 4194304 0) ∗
    ConLecheX86.Compose.OuterPins.C16.DumpCellsR (Wof a) (Wof a + 268435456#64)
      ⟨⟨List.replicate 4096 0, List.replicate 131072 0⟩, [0, 0], sb, sbuf, 0, cap⟩))
  refine supp_pure_sep fun hp => ?_
  have hsl : sbuf.length = cap := hp.2.2.2.1.2.2.1
  refine supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ ?_)))
  · unfold ConLecheX86.Prove.Pins.PinWords
    exact supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB 1416 (by decide) (by decide)))
      (supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB 1424 (by decide) (by decide)))
        (supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB 848 (by decide) (by decide)))
          (supp_pt64 _ _ (word_rgKw2 hB 856 (by decide) (by decide)))))
  · rw [hbuf]
    refine supp_bytesRO _ _ (by rw [ConLecheX86.Prove.Pins.bitsOf_length]; omega) fun x b hx => ?_
    rw [ConLecheX86.Prove.Pins.bitsOf_length] at hx
    exact ⟨Or.inl ⟨(x - a.pins).toNat, hx, toNat_eq_add_sub x a.pins⟩, trivial⟩
  · refine supp_words64 _ _ (by simp only [List.length_replicate]; omega) fun x b hx => pn_rgKw hok hB hS x b ?_
    simp only [List.length_replicate] at hx
    omega
  · refine supp_bytes _ _ fun x b hx => pn_sub hok hB hS 2097152 4194304 (by decide) x b ?_
    simp only [List.length_replicate] at hx
    exact hx
  · exact supp_dumpR hok hB hS sb sbuf cap hsl hstr hcls htabs

/-! ## 5. h8, F11's room, the front, the cap words -/

/-- **F11's room at the entry ghost `ibEntryM`**: the three room words and the room inside the map's
area `(ib, cIb)`. -/
theorem supp_f11 [XHost] {L2 : ConLecheX86.Model.Lim2} {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    (hok : ElOK a) (hB : BootOK a) (hS : SliceOk a.work a.wlen)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (hM : M = mapOf a) (B : BitVec 64)
    (σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2) :
    Supp (RgKw code ro k0 k1 a) (ConLecheX86.F2.Compose.OuterF11M.cells (L2 := L2) M (Wof a) B σ
      (ConLecheX86.F2.Compose.FrPost.CellsM.ibEntryM M (Wof a))) := by
  subst hM
  have hIB := area_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1) hok hB hS (mapOf a).ib (mapOf a).cIb
    (map_facts hok).2.1 (ConLecheX86.F2.Compose.OuterF11M.ib_mem_areas _)
  rw [ConLecheX86.F2.Compose.OuterF11M.cells_eq]
  refine supp_pure_sep fun hp => ?_
  have hlim : (Wof a + BitVec.ofNat 64 ((mapOf a).ib + (mapOf a).cIb)).toNat -
      (Wof a + BitVec.ofNat 64 (mapOf a).ib).toNat = (mapOf a).cIb := hp.1.2.2.2
  unfold ConLecheX86.Prove.F11.IbRoom
  refine supp_sepConj (supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB 936 (by decide) (by decide)))
    (supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB 944 (by decide) (by decide)))
      (supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB 952 (by decide) (by decide)))
        (supp_memRegion _ _ fun x b hx => hIB x b ?_)))) (supp_memRegion _ _ fun x b hx => ?_)
  · change (x - (Wof a + BitVec.ofNat 64 (mapOf a).ib)).toNat <
      (Wof a + BitVec.ofNat 64 ((mapOf a).ib + (mapOf a).cIb)).toNat -
        (Wof a + BitVec.ofNat 64 (mapOf a).ib).toNat at hx
    omega
  · change (x - (Wof a + BitVec.ofNat 64 (mapOf a).ib)).toNat <
      (Wof a + BitVec.ofNat 64 (mapOf a).ib).toNat - (Wof a + BitVec.ofNat 64 (mapOf a).ib).toNat at hx
    omega

/-- **The cap words at the entry ghost `capGJ`**: twelve words of the state block. -/
theorem supp_cap [XHost] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    (hB : BootOK a) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (inl L : Nat) :
    Supp (RgKw code ro k0 k1 a) (ConLecheX86.F2.Compose.OuterCap.capWords (Wof a)
      (ConLecheX86.F2.Compose.FrPost.FrameJ5.capGJ M (Wof a) inl L)) := by
  unfold ConLecheX86.F2.Compose.OuterCap.capWords
  exact supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB _ (by decide) (by decide))) <|
    supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB _ (by decide) (by decide))) <|
    supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB _ (by decide) (by decide))) <|
    supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB _ (by decide) (by decide))) <|
    supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB _ (by decide) (by decide))) <|
    supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB _ (by decide) (by decide))) <|
    supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB _ (by decide) (by decide))) <|
    supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB _ (by decide) (by decide))) <|
    supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB _ (by decide) (by decide))) <|
    supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB _ (by decide) (by decide))) <|
    supp_sepConj (supp_pt64 _ _ (word_rgKw2 hB _ (by decide) (by decide))) <|
    supp_pt64 _ _ (word_rgKw2 hB _ (by decide) (by decide))

/-! ## 6. h8 at the outer part of `MMi a` and the block's return ghost -/

/-- **The outer part of `MMi a`'s view**. -/
abbrev OA [XHost] (a : CallArgs) :
    ConLecheX86.F2.Prove.F9.IfaceWhole.Outer ((ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size) :=
  ConLecheX86.F2.Compose.ValueM.outerAt ((ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size)
    (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M (ConLecheX86.F2.Compose.ValueM.mapAtOf a).Lw

theorem supp_outer_at [XHost] (k0 k1 : Nat) (hr : Code ConLecheX86.Text.Version14.rodata k1) (a : CallArgs)
    (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a)
    (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a)
    (hsb : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase =
      ((ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).wi : ConLecheX86.Prove.F1.PgView.LImg).sbase) :
    Supp (RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a)
      ((OA a).cells (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
        (ConLecheX86.F2.Prove.F9.IfaceWhole.DG.o (O := OA a)
          (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0)) := by
  have hok : ElOK a := hc.1
  have hB : BootOK a := hc.2.1
  have hS : SliceOk a.work a.wlen := hc.2.2.2.2.1
  have hpb : a.pb.size < 2 ^ 64 := hc.2.2.2.2.2.2.1
  have hMa : (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M = mapOf a := ConLecheX86.F2.Compose.ValueM.mapAtOf_M hok
  have hSB := area_rgKw (code := ConLecheX86.Text.Version14.code) (ro := ConLecheX86.Text.Version14.rodata) (k0 := k0) (k1 := k1)
    hok hB hS (mapOf a).strbuf (mapOf a).cStrbuf (map_facts hok).1
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have hstr : ∀ x b, (x - (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase).toNat <
      (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.cStrbuf →
      RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a x (.rw b) := by
    intro x b hx
    rw [hsb, hMa] at hx
    exact hSB x b hx
  show Supp _ ((ConLecheX86.F2.Compose.OuterCap.theOuterCM _ _ _ _).cells _ _ _ _)
  refine supp_sepConj (supp_sepConj ?_ (supp_sepConj ?_ supp_emp)) (supp_pure_sep fun _ => ?_)
  · have h1 := supp_pins (L2 := (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size) hok hB hS hpb
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0 rfl
      (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbuf
      (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.cStrbuf hstr (ConLecheX86.F2.Compose.PinsM.HostTie.supp_cls hr)
      (ConLecheX86.F2.Compose.PinsM.HostTie.supp_pinTabsC16 hr)
    show Supp _ (ConLecheX86.F2.Compose.OuterPins.C16.cells (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) _ _)
    show Supp _ (ConLecheX86.F2.Compose.OuterPins.C16.cells (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0 _)
    show Supp _ (ConLecheX86.F2.Compose.OuterPins.C16.cells (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) _ (ConLecheX86.Compose.FrPost.C16.pinsEntry _ _ _ _ _))
    show Supp _ (ConLecheX86.F2.Compose.OuterPins.C16.cells (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) _ (ConLecheX86.Compose.FrPost.C16.pinsEntry (Wof a) a.pins (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbuf (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.cStrbuf))
    exact h1
  · exact supp_f11 (L2 := (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size) hok hB hS _ hMa
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
  · exact supp_cap hB _ a.b.size (Lof a)

/-! ## 7. h7 and h8 in the form of `hsupp`'s premises -/

/-- **h7 in `hsupp`'s form**. -/
theorem h7 : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (k0 k1 : Nat), ∀ (a : CallArgs) g,
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a →
    ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
      ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    Supp (RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a)
      (ConLecheX86.Prove.F7.KnotWords (Wof a)
        (ConLecheX86.F2.Prove.F9.IfaceWhole.DG.lim (O := OA a)
          (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0)
        (ConLecheX86.F2.Prove.F9.IfaceWhole.DG.phi (O := OA a)
          (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0) false) :=
  fun _ _ _ _ hc _ => supp_knot hc.2.1 _ _ _

theorem h8 : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (k0 k1 : Nat), Code ConLecheX86.Text.Version14.code k0 → Code ConLecheX86.Text.Version14.rodata k1 →
    ∀ (a : CallArgs) g,
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a →
    ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
      ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase =
      ((ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).wi : ConLecheX86.Prove.F1.PgView.LImg).sbase →
    Supp (RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a)
      ((OA a).cells (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
        (ConLecheX86.F2.Prove.F9.IfaceWhole.DG.o (O := OA a)
          (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0)) :=
  fun k0 k1 _ hr a g hc _ hsb => supp_outer_at k0 k1 hr a g hc hsb

end ConLecheX86.F2.Compose.PinsM.HsuppPO
