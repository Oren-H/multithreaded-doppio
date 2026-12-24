import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Second

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Hand.Lp (UsedSpec LpInvU DictOK Claim stepU kidsU uAll cat2 uAll_single)
open ConLecheX86.Hand.Prove.Lpu (UArgs UCells RCells tOff tOff8 tWords uidx uslot)
open ConLecheX86.F2.Prove.Kept.Fresh (RArgs rwCells RwRes FreshW NameOK tag_of2)
open ConLecheX86.F2.Prove.Kept.Fresh.E (Kid any_front SetRuns)
open ConLecheX86.Prove.Kept.Fresh (Bin nodes_of_viewE viewE_of_decodeE crGo_fvar seqW_true seqW_false dec_bin dec_fvar)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

variable [XHost]

omit [XHost] in
/-- A node's names are its children's. -/
theorem names_step {x : NArgs} {w : NodeE} (hU : UsedSpec x.r.st x.U) (hw : x.r.st.viewE? x.r.h = some w) (hlp : x.r.st.hasLP x.r.h = true) : x.U x.r.h = uAll x.U (kidsU (.e w)) := by
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hw
  rw [UsedSpec.step hU (v := .e w) (by simp [Store.node?, hent, hentv]) True.intro hlp]
  rfl

omit [XHost] in
theorem names_two {x : NArgs} {w : NodeE} {f a : Handle} (hU : UsedSpec x.r.st x.U) (hw : x.r.st.viewE? x.r.h = some w) (hlp : x.r.st.hasLP x.r.h = true) (hb : Bin w f a) : Names2 x f a := by
  unfold Names2
  rw [names_step hU hw hlp]
  rcases hb with rfl | rfl | rfl <;> (show cat2 (x.U f) (uAll x.U [a]) = _; rw [uAll_single])

set_option maxHeartbeats 1000000 in
/-- **The entry**: the guard and the tag. -/
theorem r_entry {k : Nat} (hk : XInfixAt goCode k) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (gcuts x R ra t).Region (NOut x R ra t) .entry := by
  xenter hk
  obtain ⟨hr, hdf, hstat, hlo, hrS, hwB, hwf, har, hdec, hdi⟩ := hpre
  have hs : R0 t s := ⟨by rw [hr], ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr]⟩, hdf, by rw [hr]⟩
  obtain ⟨v, hv⟩ := viewE_of_decodeE hdec
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  obtain ⟨hhdr, hfld⟩ := har.node x.r.h ent hent
  have hhdr' : HdrOK (hdrAt x.r.us s.regs.rdi.toBitVec.toNat) ent.node ent.hdr (x.r.vis.contains x.r.h) := by rw [hr, hdi]; exact hhdr
  obtain ⟨hr1, hr2⟩ := unit_room hwf har hv
  have hlen : x.r.us.length = x.r.st.cap := har.len
  have hcap := hwf.cap_le
  have hB : RdOK s.regs.r15.toBitVec (4 * x.r.us.length) := by rw [hr]; exact hwB
  have hS : RdOK s.regs.r14.toBitVec 4096 := by rw [hr]; exact hrS
  have hcap32 : x.r.us.length ≤ 2 ^ 32 := by omega
  have hdi' : s.regs.rdi.toBitVec.toNat = x.r.h := by rw [hr]; exact hdi
  try simp only [Handle] at hdi hdi' hr1 hr2
  have hix : s.regs.rdi.toBitVec.toNat < x.r.us.length := by omega
  have hst : s.regs.rsp.toBitVec.ult x.r.lim = false → Stat x t := fun hg => hstat (by rw [hr] at hg; simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg)
  show wpS _ _ _ _ (Satisfies (OMem x R ra t x.st0))
  unfold OMem NCells rwCells RCells
  rw [← hr]
  simp only [NArgs.st0]
  xrun hk
  ·
    xend
    refine .inr (.inr ⟨?_, rfl, ?_⟩)
    · exact ⟨GiveUp.exhausted, by rw [hr], by rw [hr], hdf, ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact any_front (Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm)
  · have ht := tag_of2 hhdr' (k := 5) (by decide) (by assumption)
    rw [hentv] at ht
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .app f a := by cases v <;> simp [tagOf] at ht ⊢
    rw [hentv] at hfld
    have hb : Bin (.app f a) f a := .inl rfl
    obtain ⟨hf, ha, hdf', hda⟩ := dec_bin hv hb hdec
    have hst := hst (by assumption)
    xcut (.two f a)
    · exact ⟨hs, hst, ⟨⟨_, hv, hb⟩, hf, ha, hdf', hda, hfld.1, hfld.2, names_two hst.fix.used hv hst.lp hb⟩⟩
    · unfold OMem NCells rwCells RCells; rw [← hr]; simp only [NArgs.st0]; xsep hm
  · have ht := tag_of2 hhdr' (k := 6) (by decide) (by assumption)
    rw [hentv] at ht
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .lam f a := by cases v <;> simp [tagOf] at ht ⊢
    rw [hentv] at hfld
    have hb : Bin (.lam f a) f a := .inr (.inl rfl)
    obtain ⟨hf, ha, hdf', hda⟩ := dec_bin hv hb hdec
    have hst := hst (by assumption)
    xcut (.two f a)
    · exact ⟨hs, hst, ⟨⟨_, hv, hb⟩, hf, ha, hdf', hda, hfld.1, hfld.2, names_two hst.fix.used hv hst.lp hb⟩⟩
    · unfold OMem NCells rwCells RCells; rw [← hr]; simp only [NArgs.st0]; xsep hm
  · have ht := tag_of2 hhdr' (k := 7) (by decide) (by assumption)
    rw [hentv] at ht
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .forallE f a := by cases v <;> simp [tagOf] at ht ⊢
    rw [hentv] at hfld
    have hb : Bin (.forallE f a) f a := .inr (.inr rfl)
    obtain ⟨hf, ha, hdf', hda⟩ := dec_bin hv hb hdec
    have hst := hst (by assumption)
    xcut (.two f a)
    · exact ⟨hs, hst, ⟨⟨_, hv, hb⟩, hf, ha, hdf', hda, hfld.1, hfld.2, names_two hst.fix.used hv hst.lp hb⟩⟩
    · unfold OMem NCells rwCells RCells; rw [← hr]; simp only [NArgs.st0]; xsep hm
  · have ht := tag_of2 hhdr' (k := 4) (by decide) (by assumption)
    rw [hentv] at ht
    obtain ⟨c, us, rfl⟩ : ∃ c us, v = .const c us := by cases v <;> simp [tagOf] at ht ⊢
    xcut (.const c us)
    · exact ⟨hs, hst (by assumption), hv⟩
    · unfold OMem NCells rwCells RCells; rw [← hr]; simp only [NArgs.st0]; xsep hm
  · have ht := tag_of2 hhdr' (k := 3) (by decide) (by assumption)
    rw [hentv] at ht
    obtain ⟨u, rfl⟩ : ∃ u, v = .sort u := by cases v <;> simp [tagOf] at ht ⊢
    xcut (.sort u)
    · exact ⟨hs, hst (by assumption), hv⟩
    · unfold OMem NCells rwCells RCells; rw [← hr]; simp only [NArgs.st0]; xsep hm
  · have ht := tag_of2 hhdr' (k := 11) (by decide) (by assumption)
    rw [hentv] at ht
    obtain ⟨sn, i, e, rfl⟩ : ∃ sn i e, v = .proj sn i e := by cases v <;> simp [tagOf] at ht ⊢
    xcut (.proj sn i e)
    · exact ⟨hs, hst (by assumption), hv⟩
    · unfold OMem NCells rwCells RCells; rw [← hr]; simp only [NArgs.st0]; xsep hm
  · have ht := tag_of2 hhdr' (k := 8) (by decide) (by assumption)
    rw [hentv] at ht
    obtain ⟨ty, w, b, rfl⟩ : ∃ ty w b, v = .letE ty w b := by cases v <;> simp [tagOf] at ht ⊢
    xcut (.lett ty w b)
    · exact ⟨hs, hst (by assumption), hv⟩
    · unfold OMem NCells rwCells RCells; rw [← hr]; simp only [NArgs.st0]; xsep hm
  ·
    xend
    refine .inr (.inr ⟨?_, rfl, ?_⟩)
    · exact ⟨GiveUp.exhausted, by rw [hr], by rw [hr], hdf, ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact any_front (Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm)
  ·
    have ht := tag_of2 hhdr' (k := 2) (by decide) (by assumption)
    rw [hentv] at ht
    obtain ⟨i, ty, rfl⟩ : ∃ i ty, v = .fvar i ty := by cases v <;> simp [tagOf] at ht ⊢
    rw [hentv] at hfld
    obtain ⟨hty, hdt⟩ := dec_fvar hv hdec
    have hi : i < 2 ^ 32 := by
      have := hwf.fits x.r.h ent hent
      rw [hentv] at this
      simpa [Node.fits] using this
    have hst := hst (by assumption)
    have hroom := hst.room
    have hrw : crGo { x.r.st with res := {} } x.r.V x.r.lN x.r.lS {} x.r.h x.r.vis = seqW (Kid x.r ty x.r.vis) fun vis => some (true, vis.insert x.r.h) := crGo_fvar (st := { x.r.st with res := {} }) hst.new hv hty
    have hu6 : 6 ≤ (Node.e (.fvar i ty)).units := by simp [Node.units, Node.small, Node.words]
    have hW8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hr]; exact hst.wrS 8 (by omega)
    rw [area8 (by rw [hr]; omega)]
    xrun hk
    xcut (.one ty)
    · refine ⟨hs.push rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf, hst, by rw [hr], hty, hdt, by simp only [Handle]; omega, (u64At_pack hfld hi (by simp only [Handle] at hty; omega)).2, ?_, ?_, ?_⟩
      · rw [names_step hst.fix.used hv hst.lp]
        exact uAll_single _ _
      · intro vis' h; unfold RwRes; rw [hrw, h, seqW_true]
      · intro vis' h; unfold RwRes; rw [hrw, h, seqW_false]
    · rw [pmem_push hs hst.rbx]
      unfold NOpen
      rw [show x.R = s.regs.rbx.toBitVec by rw [← hst.rbx, hr]] at hm
      simp only [NArgs.st0]
      xsep hm

end ConLecheX86.Hand.F2.Prove.Kept.NamesConsts
