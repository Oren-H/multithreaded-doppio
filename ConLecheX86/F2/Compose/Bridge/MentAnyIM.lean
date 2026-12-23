import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.MentAnyI
import ConLecheX86.F2.Compose.Bridge.RfvKM
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.View
  ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
  ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf (u32s)
open ConLecheX86.F2.Prove.F11.MentionsGo (mentAnyC MAArgs EntryAfter EntryOK)
open ConLecheX86.Prove.F11.MentionsGo (mentKind names bw)
open ConLecheX86.F2.Compose.Bridge.RfvK (walkW keptOf keptOf_wb keptOf_gen keptOf_walk)
open ConLecheX86.F2.Compose.Bridge.RfvKM (kept_splitM keptOK_walkM kept_walkLenM kept_stampsM)
open ConLecheX86.F2.Compose.Bridge.MentAnyK (names_u32s bw_toNat)
open ConLecheX86.F2.Compose.Bridge.MentAnyI (u32s_map hsRO_facts hsRO_elim hsRO_intro keptOf_x)
open ConLecheX86.Prove.F11.Nest (restrictC)

namespace ConLecheX86.F2.Compose.Bridge.MentAnyIM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

/-! ## The kept tables' access facts at a new walk, over the map -/

theorem keptAcc_keptOfM {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {S B : BitVec 64}
    {k : ConLecheX86.F2.Prove.View.KeptW} {g : BitVec 32} {ws : List (BitVec 64)}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) (hl : ws.length = k.walk.length) :
    ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B (keptOf k g ws) := by
  unfold ConLecheX86.F2.Prove.View.WholeM.keptAccW at *
  rw [keptOf_x]
  dsimp only
  rw [hl]
  exact h

/-! ## The form, over the map -/

theorem mentionsAnyIC_of_mentAnyCM {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat}
    (hnd : 32 ≤ nd)
    (hwfit : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    {entry : Int64} (h : mentAnyC.Meets 0 entry) :
    (restrictC (ConLecheX86.F2.Prove.F11.G4.mentionsAnyIC T nd) (fun a => a.a.names.length < 2 ^ 60)).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  have hstI : ∀ s, I.store s = s.store := ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, I_eq, cn⟩
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.LeafReadersB.meets_resPost h) ?_
  intro y t mm R hargs hacc hmem
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hlv⟩, hrep, _, hslack, hneed, hroom⟩, hlen⟩ := hargs
  have hlive : LiveE y.σ.store y.a.e := by first | exact hlv | exact hlv.1 | exact hlv.2
  obtain ⟨hka, hracc, _, harea⟩ := hacc
  obtain ⟨vs, hvs, hrd⟩ := hsRO_facts (P := ConLecheX86.F2.Prove.F11.G4.mentionsAnyIC ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, K, I, I_eq, cn⟩ nd |>.pre y t.noMem)
    (L := y.a.pA) (hs := y.a.names)
    (Q := ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.S y.B y.x ∗
      ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))
    (by
      simp only [ConLecheX86.F2.Prove.F11.G4.mentionsAnyIC, ConLecheX86.F2.Prove.F11.ibC]
      exact X86WP.Heap.Entails.of_eq (by ac_rfl)) hmem
  have hvs' : vs = u32s y.a.names := by rw [← hvs, u32s_map]
  subst hvs'
  have hb : ∀ x ∈ y.a.names, x < 2 ^ 32 := by
    intro x hx
    rw [← hvs] at hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    exact a.isLt
  have hlenu : (u32s y.a.names).length = y.a.names.length := List.length_map _
  have hwf : y.σ.store.WF2 := hrep.1.wf2
  have hwl : y.x.kept.walk.length = aWords := kept_walkLenM hrep.2.2.2.2
  have hst : StampsLe y.x.kept.gen y.x.kept.walk := kept_stampsM hrep.2.2.2.2
  have h32 : y.a.e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hlive
  simp only at hneed
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have hdi' : t.regs.rdi.toBitVec = y.a.pA := hdi
  obtain ⟨Rk, hR⟩ := kept_splitM M y.S y.B y.x.kept
  have hR0 : ConLecheX86.F2.Prove.View.WholeM.keptCellsW M y.S y.B y.x.kept = (Rk ∗ walkW y.S y.x.kept) := hR y.x.kept.gen y.x.kept.walk
  refine ⟨⟨⟨y.σ.store, y.x.img.us, y.lim, y.x.kept.gen, y.x.kept.wb, y.x.kept.walk, y.lo⟩, u32s y.a.names⟩,
    (((y.S + 72#64) ↦₆₄ BitVec.ofNat 64 y.x.img.top) ∗ ((y.S + 80#64) ↦₆₄ BitVec.ofNat 64 y.x.img.limit) ∗ ((y.S + 88#64) ↦₆₄ BitVec.ofNat 64 (y.x.img.limit - 3)) ∗
      HotCellsApp2 y.S y.x.img.tapp ∗
      HotCellsLam2 y.S y.x.img.tlam ∗
      HotCellsPi2 y.S y.x.img.tpi) ∗
      ConLecheX86.F2.Prove.View.wT.cells y.S y.x.tv ∗ ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ Rk ∗
      ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S false ∗
      IbRoom y.S y.rb y.rt y.rl,
    ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    simp only [restrictC, ConLecheX86.F2.Prove.F11.G4.mentionsAnyIC, ConLecheX86.F2.Prove.F11.ibC]
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (hsRO_elim _ _))))) ?_
    simp only [mentAnyC, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.Prove.F11.WalkCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, hR0, walkW, StoreCells2, h14', h15', hdi']
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)
  ·
    refine ⟨hwf, hrep.1.arena, ?_, ?_, ⟨hwl, hst, ?_, hwfit _ _ _ hrep⟩, ?_, ?_, ?_⟩
    · show t.noMem.regs.rdx.toBitVec.toNat < 2 ^ 32
      rw [hdx]; exact h32
    · show (y.σ.store.viewE? t.noMem.regs.rdx.toBitVec.toNat).isSome
      rw [hdx]; exact hlive
    · show y.lo.toNat + 48 ≤ y.lim.toNat
      unfold cStackSlack at hslack; omega
    · show t.noMem.regs.rsi.toBitVec = BitVec.ofNat 64 (u32s y.a.names).length
      apply BitVec.eq_of_toNat_eq
      rw [hsi, hlenu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · show (u32s y.a.names).length < 2 ^ 60
      rw [hlenu]; exact hlen
    · show y.lo.toNat + 32 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, harea⟩, ?_⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * y.x.img.us.length)
      rw [h15]; exact RdOK.of_wr hka.1.2.1
    · show RdOK (t.noMem.regs.r14.toBitVec + 56#64) 8
      rw [h14]; exact RdOK.of_wr (hka.1.1.sub 56 8 (by omega))
    · show WrOK (t.noMem.regs.r14.toBitVec + 532#64) 4
      rw [h14]; exact hka.1.1.sub 532 4 (by omega)
    · show RdOK (t.noMem.regs.r14.toBitVec + 928#64) 8
      rw [h14]; exact RdOK.of_wr (hka.1.1.sub 928 8 (by omega))
    · show WrOK y.x.kept.wb (8 * aWords)
      rw [← hwl]; first | exact hka.2.2.2.2.2.2.2.2.2 | exact hka.2.2.2.2.2.2.2.2.2.1
    · show RdOK t.noMem.regs.rdi.toBitVec (4 * (u32s y.a.names).length)
      rw [hdi]; exact hrd
  ·
    intro s
    simp only [mentAnyC]
    rw [sepConj_assoc]
    refine Entails.pure_left fun hres => ?_
    simp only [sepConj_sepExists, sepExists_sepConj]
    refine sepExists_elim fun gen' => sepExists_elim fun mws' => ?_
    simp only [sepConj_pure_left_comm, sepConj_assoc]
    refine pure_elim fun hP => ?_
    obtain ⟨hl', hs', _⟩ := hP
    have hwfI : (I.store y.σ).WF := by rw [hstI]; exact hwf.toWF
    have heI : ((I.store y.σ).viewE? y.a.e).isSome := by rw [hstI]; exact hlive
    have hm : @mentionsAnyConst RState I y.a.names y.a.e y.σ = .ok (mentP y.σ.store y.a.names y.a.e, y.σ) := by
      have := @mentionsAnyConst_run RState I y.σ hwfI y.a.names y.a.e heI h32
      rw [hstI] at this
      exact this
    have hres' : resB (mentP y.σ.store y.a.names y.a.e) y.σ s := by
      have hr : s.regs.rax.toBitVec = bw (mentP y.σ.store (names (u32s y.a.names)) t.regs.rdx.toBitVec.toNat) :=
        hres
      show s.regs.rax.toBitVec.toNat = _
      rw [hr, names_u32s hb, show t.regs.rdx.toBitVec.toNat = y.a.e from hdx, bw_toNat]
    have hkrep : KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.fe
        (⟨y.x.img, y.x.tv, y.x.env, keptOf y.x.kept gen' mws', y.x.hs⟩ : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) y.σ :=
      ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, keptOK_walkM hrep.2.2.2.2 hl' hs'⟩
    have hgeom : KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.x
        (⟨y.x.img, y.x.tv, y.x.env, keptOf y.x.kept gen' mws', y.x.hs⟩ : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) :=
      ⟨⟨rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩, (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).tGeom_refl _, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl'.trans hwl.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩
    have hacc' : KAcc (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.S y.B
        (⟨y.x.img, y.x.tv, y.x.env, keptOf y.x.kept gen' mws', y.x.hs⟩ : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) :=
      ⟨hka.1, hka.2.1, hka.2.2.1, hka.2.2.2.1, keptAcc_keptOfM (M := M) (S := y.S) (B := y.B) hka.2.2.2.2 (hl'.trans hwl.symm)⟩
    refine Entails.sepExists_right (mentP y.σ.store y.a.names y.a.e) (Entails.sepExists_right y.σ
      (Entails.sepExists_right (⟨y.x.img, y.x.tv, y.x.env, keptOf y.x.kept gen' mws', y.x.hs⟩ : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ (Entails.sepExists_right y.rt ?_))))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hm, hres', hkrep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom _ hgeom, hacc', Store.Ext.refl _,
      Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _, Nat.le_refl _, hroom⟩)
    simp only [Nat.sub_self, memRegion_zero, emp_sepConj]
    refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (hsRO_intro hb (by rw [← hlenu]; exact hrd))))))
    simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.Prove.F11.WalkCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, hR, keptOf_wb, keptOf_gen, keptOf_walk, walkW,
      StoreCells2, h14', h15', hdi']
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)

theorem mentionsAnyIC_of_mentAnyCM' {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat}
    (hnd : 32 ≤ nd)
    (hwfit : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    {entry : Int64} (h : mentAnyC.Meets 0 entry) : (ConLecheX86.F2.Prove.F11.G4.mentionsAnyIC T nd).Meets 0 entry := by
  intro x R ra t hcall hargs hacc hstk
  refine mentionsAnyIC_of_mentAnyCM M L T hV hnd hwfit h x R ra t hcall ⟨hargs, ?_⟩ hacc hstk
  have hb : x.a.names.length < 2 ^ 32 := hargs.2.2.1.2.2.2.2
  omega

end ConLecheX86.F2.Compose.Bridge.MentAnyIM
