import ConLecheX86.F2.FlushCone.Cap16.PartPromoteEntryInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopEntry
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Env (tableOfK)
open ConLecheX86.F2.Prove.Env (EnvRep)

namespace ConLecheX86.F2.Prove.Cap16.Top.Entry238

open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Prove.Cap16.Top.Entry54
open ConLecheX86.F2.Flush.Promote

variable [XHost]

omit [XHost] in
theorem entryArgs_of {V : Tables2} (x : PromoArgs2 V) (henv : EnvAtBoundary2 x) (hcut : CutStoreOK2 x)
    (hbefore : BeforeRehash2 x) : EntryArgs x where
  below_scan := henv.below_scan
  below_scan_tab := henv.below_scan_tab
  imgok := hcut.imgok
  lit := hcut.lit
  vok := hcut.vok
  rep := hcut.rep
  packed := hcut.packed
  nodes_below := hbefore.cut.nodes_below
  ctx := hbefore.cut.ctx
  top := hbefore.cut.top

theorem inv_at_zone_ghost {V : Tables2}
    (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi → PayloadOK2 st img.us)
    (x : PromoArgs2 V) (sc : Scr V) (hsc : SrcIs V x.st x.sb sc) (hold : sc.old = scrW x) (hzone : ZoneOK2 x) (henv : EnvAtBoundary2 x) (hcut : CutStoreOK2 x)
    (hbefore : BeforeRehash2 x) (harena : ArenaOK2 x.st x.img.us) (hpay : PayloadOK2 x.st x.img.us) :
    Inv x (entryGhostZ x sc) (fun _ c => c) (fun _ => []) :=
  entry_inv hP x sc hsc hold hzone henv harena hpay hbefore.imgs.1.wf2 (entryArgs_of x henv hcut hbefore)

theorem entry_inv_region {V : Tables2} (x : PromoArgs2 V) (sc : Scr V) : ConLecheX86.F2.Prove.Cap16.Top.Entry.EntryInv x sc := by
  intro hsc hold hP _hafter hbefore hzone henv hcut harena hpay _hlr
  exact inv_at_zone_ghost hP x sc hsc hold hzone henv hcut hbefore harena hpay

end ConLecheX86.F2.Prove.Cap16.Top.Entry238
