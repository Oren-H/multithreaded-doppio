import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.M1.LinkBase
import ConLecheX86.M4a.Names
import ConLecheX86.M3k.EnvGrow
import ConLecheX86.M3c.Whnf
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.EnvKView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-! ## NAMES -/

/-- The view's lookup reads the store only through the declaration numbers. -/
theorem findV_of_decl {st st' : Store} (hd : st'.decl = st.decl) (fe : EnvV) (n : Handle) :
    fe.findV st' n = fe.findV st n := by
  have h := ConLecheX86.Prove.Env.declOf_eq hd n
  show (match fe.ovl.find? (fun c => c.cv.name == n) with
      | some c => some c
      | none => (match st'.declOf n with | i + 1 => fe.base.consts[i]? | 0 => none)) =
    (match fe.ovl.find? (fun c => c.cv.name == n) with
      | some c => some c
      | none => (match st.declOf n with | i + 1 => fe.base.consts[i]? | 0 => none))
  rw [h]

theorem NamesOK.of_step {st st' : Store} {fe : EnvV} (h : ConLecheX86.Prove.F7.NamesOK st fe) (hx : st.Ext st')
    (hd : st'.decl = st.decl) : ConLecheX86.Prove.F7.NamesOK st' fe := by
  intro n c hf
  rw [findV_of_decl hd] at hf
  exact ConLecheX86.Prove.F7.CNames.ext hx (h n c hf)

/-! ## TYPES, TABLE CTORS, LIVES -/

/-- The table lookup reads the store only through the declaration numbers. -/
theorem findTableV_of_decl {st st' : Store} (hd : st'.decl = st.decl) (fe : EnvV) (T : Handle) :
    fe.findTableV st' T = fe.findTableV st T := by
  unfold EnvV.findTableV
  rw [findV_of_decl hd]

theorem FoundTypes.of_step {st st' : Store} {fe : EnvV} (h : ConLecheX86.Prove.F7.FoundTypes st fe) (hx : st.Ext st')
    (hd : st'.decl = st.decl) : ConLecheX86.Prove.F7.FoundTypes st' fe := by
  intro n c hf
  rw [findV_of_decl hd] at hf
  exact ConLecheX86.Prove.F7.isSome_decodeE_of_ext hx (h n c hf)

theorem TableCtors.of_step {st st' : Store} {fe : EnvV} (h : ConLecheX86.Prove.F7.TableCtors st fe) (hx : st.Ext st')
    (hd : st'.decl = st.decl) : ConLecheX86.Prove.F7.TableCtors st' fe := by
  intro T tb hf
  rw [findTableV_of_decl hd] at hf
  exact ConLecheX86.Prove.F7.IsNameN.ext hx (h T tb hf)

theorem TableBodies.of_step {st st' : Store} {fe : EnvV} (h : ConLecheX86.Prove.F7.TableBodies st fe) (hx : st.Ext st')
    (hd : st'.decl = st.decl) : ConLecheX86.Prove.F7.TableBodies st' fe := by
  intro T tb hf b hb
  rw [findTableV_of_decl hd] at hf
  exact ConLecheX86.Prove.F7.isSome_decodeE_of_ext hx (h T tb hf b hb)

theorem FoundLives.of_step {st st' : Store} {fe : EnvV} (h : ConLecheX86.Prove.F7.FoundLives st fe) (hx : st.Ext st')
    (hd : st'.decl = st.decl) : ConLecheX86.Prove.F7.FoundLives st' fe := by
  intro n c hf
  rw [findV_of_decl hd] at hf
  exact ConLecheX86.Prove.F7.ConstLive.ext hx (h n c hf)

theorem FoundDecs.of_step {st st' : Store} {fe : EnvV} (h : ConLecheX86.Prove.F7.FoundDecs st fe) (hx : st.Ext st')
    (hd : st'.decl = st.decl) : ConLecheX86.Prove.F7.FoundDecs st' fe := by
  intro n c hf
  rw [findV_of_decl hd] at hf
  exact ConLecheX86.Prove.F7.ConstDecs.ext hx (h n c hf)

/-! ## Name flags -/

/-- **NAME FLAGS**: every name node's word 2 carries its flag number. -/
def NameFlagsOK (st : Store) (wk : Wk) (ws : List (BitVec 32)) : Prop :=
  ∀ n v, st.node? n = some (.n v) → ConLecheX86.Prove.F7.NFlagW wk n (u64At ws (n + 4))

/-- **Name flags across a change of the image**: an old name node keeps its word 2, a new name node's word 2 is 0,
and the well-known names are old name nodes. -/
theorem NameFlagsOK.of_words {st st' : Store} {wk : Wk} {ws ws' : List (BitVec 32)} (h : NameFlagsOK st wk ws)
    (hwk : ConLecheX86.Prove.F7.WkNames st wk) (hx : st.Ext st')
    (hold : ∀ n v, st.node? n = some (.n v) → u64At ws' (n + 4) = u64At ws (n + 4))
    (hnew : ∀ n v, st'.node? n = some (.n v) → st.node? n = none → u64At ws' (n + 4) = 0#64) :
    NameFlagsOK st' wk ws' := by
  intro n v hn
  cases hs : st.node? n with
  | none => rw [hnew n v hn hs]; exact ConLecheX86.Prove.F7.nflagW_zero hwk hs
  | some w =>
    have hw' := ConLecheX86.Prove.Env.node_ext hx hs
    rw [hn] at hw'
    have hwv : w = .n v := (Option.some.inj hw').symm
    subst hwv
    rw [hold n v hs]; exact h n v hs

/-- A store step keeps an old name node's word 2. -/
theorem w2_storeStep {st st' : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hs : StoreStep2 st st' img img')
    {n : Handle} {v : NodeN} (hn : st.node? n = some (.n v)) : u64At img'.us (n + 4) = u64At img.us (n + 4) := by
  have hlt := ConLecheX86.F2.Prove.Env.name_word_lt_top2 hok.wf2 hn
  exact ConLecheX86.Prove.Store.u64At_congr (fun m hm => hs.1.old m (by rw [hok.top]; simp only [Handle] at *; omega))

/-- A name node a store step makes has word 2 = 0. -/
theorem w2_new_storeStep {st st' : Store} {img img' : StoreImg2} (hs : StoreStep2 st st' img img')
    {n : Handle} {v : NodeN} (hn : st'.node? n = some (.n v)) (hn0 : st.node? n = none) :
    u64At img'.us (n + 4) = 0#64 := by
  have hn' : (st'.nodes[n]?).map Entry.node = some (.n v) := hn
  have hn0' : (st.nodes[n]?).map Entry.node = none := hn0
  rw [Option.map_eq_some_iff] at hn'
  rw [Option.map_eq_none_iff] at hn0'
  obtain ⟨ent, hent, hnode⟩ := hn'
  exact hs.2.1 n ent hent hn0' 2 (by rw [hnode]; simp [cacheWords2, Node.small, ConLecheX86.Prove.F7.cacheWords])

theorem NameFlagsOK.of_step {st st' : Store} {img img' : StoreImg2} {wk : Wk} (h : NameFlagsOK st wk img.us)
    (hwk : ConLecheX86.Prove.F7.WkNames st wk) (hok : StoreImgOK2 st img) (hx : st.Ext st') (hs : StoreStep2 st st' img img') :
    NameFlagsOK st' wk img'.us :=
  h.of_words hwk hx (fun _ _ hn => w2_storeStep hok hs hn) (fun _ _ hn hn0 => w2_new_storeStep hs hn hn0)

/-! ## Exact operation flags -/

def NameFlagsX (st : Store) (fe : EnvV) (ws : List (BitVec 32)) : Prop :=
  ∀ (c : Handle) (v : NodeN), st.node? c = some (.n v) → ∀ op : ConLeche.Cached.NatBinOp,
    ConLecheX86.Model.M3c.natBinOpOfH? fe c = some op ↔ (u64At ws (c + 4) >>> 32).toNat % 32 = op.ctorIdx + 9

/-- Exact flags at another view with the same well-known names (an overlay push or pop). -/
theorem NameFlagsX.of_wk {st : Store} {fe fe' : EnvV} {ws : List (BitVec 32)} (h : NameFlagsX st fe ws)
    (hw : fe'.wk = fe.wk) : NameFlagsX st fe' ws := by
  intro c v hn op
  rw [ConLecheX86.Prove.F7.natBinOpOfH?_wk hw c]
  exact h c v hn op

/-- **Exact flags across a change of the image**: an old name node keeps its word 2, a new name node's word 2 is 0
(flag 0, and it is no well-known name, so the test answers `none`). -/
theorem NameFlagsX.of_words {st st' : Store} {fe : EnvV} {ws ws' : List (BitVec 32)} (h : NameFlagsX st fe ws)
    (hwk : ConLecheX86.Prove.F7.WkNames st fe.wk) (hx : st.Ext st')
    (hold : ∀ n v, st.node? n = some (.n v) → u64At ws' (n + 4) = u64At ws (n + 4))
    (hnew : ∀ n v, st'.node? n = some (.n v) → st.node? n = none → u64At ws' (n + 4) = 0#64) :
    NameFlagsX st' fe ws' := by
  intro c v hn op
  cases hs : st.node? c with
  | none =>
    rw [ConLecheX86.Prove.F7.natBinOpOfH?_none (ConLecheX86.Prove.F7.ne_wk_of_none hwk hs)]
    have h0 : u64At ws' (c + 4) = 0 := hnew c v hn hs
    have hz : ((0 : BitVec 64) >>> 32).toNat = 0 := by rw [BitVec.toNat_ushiftRight]; rfl
    rw [h0, hz]
    simp only [reduceCtorEq, false_iff, Nat.zero_mod]
    all_goals omega
  | some w =>
    have hw' := ConLecheX86.Prove.Env.node_ext hx hs
    rw [hn] at hw'
    have hwv : w = .n v := (Option.some.inj hw').symm
    subst hwv
    have e : u64At ws' (c + 4) = u64At ws (c + 4) := hold c v hs
    rw [e]; exact h c v hs op

theorem NameFlagsX.of_step {st st' : Store} {img img' : StoreImg2} {fe : EnvV} (h : NameFlagsX st fe img.us)
    (hwk : ConLecheX86.Prove.F7.WkNames st fe.wk) (hok : StoreImgOK2 st img) (hx : st.Ext st') (hs : StoreStep2 st st' img img') :
    NameFlagsX st' fe img'.us :=
  h.of_words hwk hx (fun _ _ hn => w2_storeStep hok hs hn) (fun _ _ hn hn0 => w2_new_storeStep hs hn hn0)

/-! ## Declaration words -/

private theorem node_of_viewN' {st : Store} {h : Handle} {w : NodeN} (hv : st.viewN? h = some w) :
    st.node? h = some (.n w) := by
  unfold Store.viewN? at hv
  split at hv
  · rename_i v hn
    cases hv
    exact hn
  · cases hv

private theorem viewN_of_decodeN' {st : Store} {h : Handle} (hd : (st.decodeN h).isSome = true) :
    ∃ w, st.viewN? h = some w := by
  cases hv : st.viewN? h with
  | none =>
    have h0 : st.decodeN h = none := by rw [Store.decodeN.eq_def, hv]
    rw [h0] at hd
    cases hd
  | some w => exact ⟨w, rfl⟩

/-- **Declaration words across a change of the image**: an old name node keeps its word 2 and its declaration
number; a new name node has word 2 = 0 and no declaration. -/
theorem _root_.ConLecheX86.F2.Prove.Store.DeclWordOK.of_words {st st' : Store} {ws ws' : List (BitVec 32)} (h : DeclWordOK2 st ws) (hwf : st.WF2)
    (hdn : ∀ g : Handle, st.declOf g ≠ 0 → ∃ v, st.node? g = some (.n v)) (hx : st.Ext st')
    (hd : st'.decl = st.decl)
    (hold : ∀ n v, st.node? n = some (.n v) → u64At ws' (n + 4) = u64At ws (n + 4))
    (hnew : ∀ n v, st'.node? n = some (.n v) → st.node? n = none → u64At ws' (n + 4) = 0#64) :
    DeclWordOK2 st' ws' := by
  intro g hg
  obtain ⟨w, hw⟩ := viewN_of_decodeN' hg
  have hn' : st'.node? g = some (.n w) := node_of_viewN' hw
  rw [ConLecheX86.Prove.Env.declOf_eq hd g]
  cases hs : st.node? g with
  | none =>
    rw [hnew g w hn' hs]
    have hd0 : st.declOf g = 0 := by
      cases hz : st.declOf g with
      | zero => rfl
      | succ m =>
        obtain ⟨u, hu⟩ := hdn g (by omega)
        rw [hs] at hu; cases hu
    rw [hd0]
    simp
  | some u =>
    have hu' := ConLecheX86.Prove.Env.node_ext hx hs
    rw [hn'] at hu'
    have huv : u = .n w := (Option.some.inj hu').symm
    subst huv
    rw [hold g w hs]
    exact h g (ConLecheX86.Prove.F7.decodeN_of_node hwf.toWF hs)

theorem _root_.ConLecheX86.F2.Prove.Store.DeclWordOK.of_step {st st' : Store} {img img' : StoreImg2} (h : DeclWordOK2 st img.us)
    (hdn : ∀ g : Handle, st.declOf g ≠ 0 → ∃ v, st.node? g = some (.n v)) (hok : StoreImgOK2 st img)
    (hx : st.Ext st') (hs : StoreStep2 st st' img img') : DeclWordOK2 st' img'.us :=
  ConLecheX86.F2.Prove.Store.DeclWordOK.of_words h hok.wf2 hdn hx (by first | exact hs.2.2 | exact hs.2.2.1) (fun _ _ hn => w2_storeStep hok hs hn)
    (fun _ _ hn hn0 => w2_new_storeStep hs hn hn0)

/-! ## The step -/

theorem envRep_of_storeStep {fe : EnvV} {st st' : Store} {img img' : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hr : EnvRep st fe img e) (hok : StoreImgOK2 st img) (hx : st.Ext st') (hs : StoreStep2 st st' img img') :
    EnvRep st' fe img' e := by
  have hg := hs.grow
  have hc := hs.fresh
  have hd : st'.decl = st.decl := hs.decl'
  refine EnvRep.of_step hok hr hx hd hg ?_
  intro h v hn hn0
  have hn' : (st'.nodes[h]?).map Entry.node = some (.n v) := hn
  have hn0' : (st.nodes[h]?).map Entry.node = none := hn0
  rw [Option.map_eq_some_iff] at hn'
  rw [Option.map_eq_none_iff] at hn0'
  obtain ⟨ent, hent, hnode⟩ := hn'
  have h2 := hc h ent hent hn0' 2 (by rw [hnode]; simp [cacheWords2, Node.small, ConLecheX86.Prove.F7.cacheWords])
  have h2' : u64At img'.us (h + 4) = 0 := h2
  show fld (u64At img'.us (h + 4)) 0 32 = 0
  rw [h2']
  rfl

structure EnvOKW (fe : EnvV) (st : Store) (img : StoreImg2) (e : ConLecheX86.Prove.Env.EnvImg) : Prop where
  rep : EnvRep st fe img e
  names : ConLecheX86.Prove.F7.NamesOK st fe
  types : ConLecheX86.Prove.F7.FoundTypes st fe
  tctors : ConLecheX86.Prove.F7.TableCtors st fe
  lives : ConLecheX86.Prove.F7.FoundLives st fe
  tbodies : ConLecheX86.Prove.F7.TableBodies st fe
  decs : ConLecheX86.Prove.F7.FoundDecs st fe
  flags : NameFlagsOK st fe.wk img.us
  wkN : ConLecheX86.Prove.F7.WkNames st fe.wk
  envDec : ConLecheX86.Prove.F7.EnvDec st fe
  /-- the names' declaration words -/
  decls : DeclWordOK2 st img.us
  /-- the exact flags of the operation names -/
  flagsX : NameFlagsX st fe img.us
  /-- THE OVERLAY DECODES: every constant on the overlay decodes, as `EnvDec` says of the table -/
  ovlDec : ConLecheX86.Prove.F7.OvlDec st fe

/-- A declared handle lies below the top: it is a
name node (`EnvRep.decl_name`). -/
theorem EnvOKW.declLive {fe : EnvV} {st : Store} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} (h : EnvOKW fe st img e)
    (hwf : st.WF2) : ∀ g : Handle, st.declOf g ≠ 0 → g < st.top := by
  intro g hg
  obtain ⟨v, hv⟩ := h.rep.decl_name g hg
  exact Nat.lt_of_le_of_lt (Nat.le_add_right g 5) (ConLecheX86.F2.Prove.Env.name_word_lt_top2 hwf hv)

/-- **A store step keeps the environment part.** -/
theorem EnvOKW.of_step {fe : EnvV} {st st' : Store} {img img' : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (h : EnvOKW fe st img e) (hok : StoreImgOK2 st img) (hx : st.Ext st') (hs : StoreStep2 st st' img img') :
    EnvOKW fe st' img' e where
  rep := envRep_of_storeStep h.rep hok hx hs
  names := h.names.of_step hx hs.decl'
  types := h.types.of_step hx hs.decl'
  tctors := h.tctors.of_step hx hs.decl'
  lives := h.lives.of_step hx hs.decl'
  tbodies := h.tbodies.of_step hx hs.decl'
  decs := h.decs.of_step hx hs.decl'
  flags := h.flags.of_step h.wkN hok hx hs
  wkN := h.wkN.ext hx
  envDec := h.envDec.of_step hx
  decls := ConLecheX86.F2.Prove.Store.DeclWordOK.of_step h.decls h.rep.decl_name hok hx hs
  flagsX := h.flagsX.of_step h.wkN hok hx hs
  ovlDec := h.ovlDec.of_ext hx

def KView.withEnv [XHost] (W : KView) : KView :=
  { W with
    Env := ConLecheX86.Prove.Env.EnvImg
    envCells := fun S _ e => ConLecheX86.Prove.Env.EnvCells S e
    envOK := EnvOKW
    envAcc := fun _ _ e => ConLecheX86.Prove.Env.EnvAcc e
    env_step := fun {_ _ _ _ _ _} hr hok hx hs => EnvOKW.of_step hr hok hx hs
    envG := ConLecheX86.Prove.Env.EnvGrow
    envG_refl := ConLecheX86.Prove.Env.EnvGrow.refl
    envG_trans := fun h1 h2 => ConLecheX86.Prove.Env.EnvGrow.trans h1 h2 }

section
variable [XHost] (W : KView)

theorem KView.withEnv_Env : (KView.withEnv W).Env = ConLecheX86.Prove.Env.EnvImg := rfl
theorem KView.withEnv_envCells (S B : BitVec 64) (e : ConLecheX86.Prove.Env.EnvImg) :
    (KView.withEnv W).envCells S B e = ConLecheX86.Prove.Env.EnvCells S e := rfl
theorem KView.withEnv_envOK (fe : EnvV) (st : Store) (img : StoreImg2) (e : ConLecheX86.Prove.Env.EnvImg) :
    (KView.withEnv W).envOK fe st img e = EnvOKW fe st img e := rfl
theorem KView.withEnv_envAcc (S B : BitVec 64) (e : ConLecheX86.Prove.Env.EnvImg) :
    (KView.withEnv W).envAcc S B e = ConLecheX86.Prove.Env.EnvAcc e := rfl

end

end ConLecheX86.F2.Prove.F7
