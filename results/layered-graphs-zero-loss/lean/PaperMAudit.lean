import SitePrism
import WideFailure
import WidthExtend
import OccupiedPrism
import ParityAll
import DonorPrice
import AttachScore
import LambdaAll
import BlockPZL
import DepthSpectrum
import FourFar
import PairWeight

-- All-root canonical layered family (WideAll / StdAll / SiteAll / SitePrism)
#print axioms WideAll.marked_bound
#print axioms WideAll.marked
#print axioms WideAll.sweep
#print axioms WideAll.all_roots
#print axioms WideAll.exact_profile
#print axioms WideAll.class_zero
#print axioms WideAll.constant_width
#print axioms WideAll.linear
#print axioms WideAll.fails
#print axioms WideAll.trim_star
#print axioms WideAll.connectivity
#print axioms WideAll.profile_exists
#print axioms WideAll.unbounded
#print axioms StdAll.class_zero
#print axioms StdAll.linear
#print axioms StdAll.strong_target
#print axioms WideAll.AllSites.noninitial
#print axioms WideAll.AllSites.exactly
#print axioms WideAll.AllSites.uniform
#print axioms WideAll.AllSites.full
#print axioms WideAll.AllSites.global_odd
#print axioms WideAll.AllSites.prism_of_pzl
#print axioms WideAll.AllSites.prism
#print axioms WideAll.AllSites.standard

-- Rooted prices, scores, ordinary vs. odd 2PP, extensions, and prisms (Occupied / Attach / Sharp / PairWeight)
#print axioms Occupied.exact_price
#print axioms Occupied.exact_scores
#print axioms Occupied.classification
#print axioms Occupied.canonical
#print axioms Occupied.truncated
#print axioms Occupied.extended_price
#print axioms Occupied.extended_scores
#print axioms Occupied.extended_classification
#print axioms Occupied.depth
#print axioms Occupied.extended_depth
#print axioms Occupied.rooted_depth
#print axioms Occupied.extended_rooted_depth
#print axioms Occupied.pzl
#print axioms Occupied.side_pzl
#print axioms Occupied.prism
#print axioms Occupied.extended_prism
#print axioms PairWeight.mono
#print axioms PairWeight.product_lower
#print axioms Attach.steps
#print axioms Attach.general
#print axioms Attach.canonical
#print axioms Attach.wave_three
#print axioms Sharp.canonical
#print axioms Sharp.linear
#print axioms Sharp.standard
#print axioms Sharp.trunc
#print axioms Sharp.prism
#print axioms Sharp.side_cap
#print axioms Sharp.attached
#print axioms Sharp.wave_three

-- Donor cutoff, zero-loss monotonicity, and arbitrary-donor PZL (Donor / ZeroLift / Receiver / Blocks / Parity)
#print axioms ZeroLift.mono
#print axioms Receiver.budget
#print axioms Donor.enough
#print axioms Donor.tight
#print axioms Donor.subset
#print axioms Donor.canonical
#print axioms Donor.truncated
#print axioms Blocks.steps
#print axioms Blocks.all_donors
#print axioms Blocks.canonical
#print axioms Blocks.truncated
#print axioms Blocks.standard
#print axioms Parity.plan
#print axioms Parity.steps
#print axioms Parity.depth
#print axioms Parity.canonical
#print axioms Parity.trunc
#print axioms Parity.standard
#print axioms Parity.attached_steps
#print axioms Parity.attached
#print axioms Parity.potential
#print axioms Parity.exact_depth
#print axioms Parity.exact_trunc
#print axioms Parity.exact_attached
#print axioms Parity.wave_three
#print axioms Parity.unbounded

-- Exact zero-loss depth for all upper widths and even-depth spectrum (Width / Spectrum)
#print axioms Width.minimum
#print axioms Width.steps
#print axioms Width.upper
#print axioms Width.lower
#print axioms Width.exact_depth
#print axioms Width.canonical
#print axioms Width.attached
#print axioms Width.exact_attached
#print axioms Spectrum.raise_width
#print axioms Spectrum.realize

-- Sharp four-missing-neighbor rooted odd-2PP (Prepub.Far)
#print axioms Prepub.Far.four_far
#print axioms Prepub.Far.degree_four
