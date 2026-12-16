module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0768 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2370,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0768_valid : lpqSparseCertificateCheck lpqOrder10Cert0768 = true := by
  decide +kernel

def lpqOrder10Cert0769 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2371,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0769_valid : lpqSparseCertificateCheck lpqOrder10Cert0769 = true := by
  decide +kernel

def lpqOrder10Cert0770 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2372,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0770_valid : lpqSparseCertificateCheck lpqOrder10Cert0770 = true := by
  decide +kernel

def lpqOrder10Cert0771 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2373,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0771_valid : lpqSparseCertificateCheck lpqOrder10Cert0771 = true := by
  decide +kernel

def lpqOrder10Cert0772 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2374,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 5), (2, 5), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 49, 25, 25, 25, 49, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ))), (479, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0772_valid : lpqSparseCertificateCheck lpqOrder10Cert0772 = true := by
  decide +kernel

def lpqOrder10Cert0773 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2375,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0773_valid : lpqSparseCertificateCheck lpqOrder10Cert0773 = true := by
  decide +kernel

def lpqOrder10Cert0774 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2376,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ))), (5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0774_valid : lpqSparseCertificateCheck lpqOrder10Cert0774 = true := by
  decide +kernel

def lpqOrder10Cert0775 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2377,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0775_valid : lpqSparseCertificateCheck lpqOrder10Cert0775 = true := by
  decide +kernel

def lpqOrder10Cert0776 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2378,
  edges := [(0, 6), (0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8)],
  demands := [(0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 49, 25, 49, 25, 25, 25],
  dualCuts := [(412, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0776_valid : lpqSparseCertificateCheck lpqOrder10Cert0776 = true := by
  decide +kernel

def lpqOrder10Cert0777 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2385,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (7, 9)],
  demands := [(1, 6), (1, 8), (2, 6), (2, 8), (3, 6), (3, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(71, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0777_valid : lpqSparseCertificateCheck lpqOrder10Cert0777 = true := by
  decide +kernel

def lpqOrder10Cert0778 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2387,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (7, 9)],
  demands := [(0, 8), (1, 6), (2, 6), (3, 6), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0778_valid : lpqSparseCertificateCheck lpqOrder10Cert0778 = true := by
  decide +kernel

def lpqOrder10Cert0779 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2388,
  edges := [(0, 6), (0, 7), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 8), (7, 8)],
  demands := [(0, 5), (3, 9), (4, 9), (5, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0779_valid : lpqSparseCertificateCheck lpqOrder10Cert0779 = true := by
  decide +kernel

def lpqOrder10Cert0780 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2389,
  edges := [(0, 6), (0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8)],
  demands := [(0, 9), (1, 9), (2, 9)],
  weights := [25, 25, 25],
  dualCuts := [(444, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0780_valid : lpqSparseCertificateCheck lpqOrder10Cert0780 = true := by
  decide +kernel

def lpqOrder10Cert0781 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2390,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (6, 7), (6, 9), (8, 9)],
  weights := [25, 49, 49, 25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(280, ((24 : ℚ) / (1 : ℚ))), (348, ((1 : ℚ) / (1 : ℚ))), (479, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0781_valid : lpqSparseCertificateCheck lpqOrder10Cert0781 = true := by
  decide +kernel

def lpqOrder10Cert0782 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2391,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0782_valid : lpqSparseCertificateCheck lpqOrder10Cert0782 = true := by
  decide +kernel

def lpqOrder10Cert0783 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2392,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 3), (0, 5), (1, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (4 : ℚ))), (16, ((25 : ℚ) / (4 : ℚ))), (342, ((25 : ℚ) / (2 : ℚ))), (463, ((25 : ℚ) / (4 : ℚ))), (475, ((25 : ℚ) / (4 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0783_valid : lpqSparseCertificateCheck lpqOrder10Cert0783 = true := by
  decide +kernel

def lpqOrder10Cert0784 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2393,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 5), (2, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (2 : ℚ))), (280, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0784_valid : lpqSparseCertificateCheck lpqOrder10Cert0784 = true := by
  decide +kernel

def lpqOrder10Cert0785 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2395,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 5), (1, 5), (2, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (463, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0785_valid : lpqSparseCertificateCheck lpqOrder10Cert0785 = true := by
  decide +kernel

def lpqOrder10Cert0786 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2397,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (2, 5), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0786_valid : lpqSparseCertificateCheck lpqOrder10Cert0786 = true := by
  decide +kernel

def lpqOrder10Cert0787 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2399,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 1), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0787_valid : lpqSparseCertificateCheck lpqOrder10Cert0787 = true := by
  decide +kernel

def lpqOrder10Cert0788 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2401,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0788_valid : lpqSparseCertificateCheck lpqOrder10Cert0788 = true := by
  decide +kernel

def lpqOrder10Cert0789 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2403,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0789_valid : lpqSparseCertificateCheck lpqOrder10Cert0789 = true := by
  decide +kernel

def lpqOrder10Cert0790 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2404,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (2, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0790_valid : lpqSparseCertificateCheck lpqOrder10Cert0790 = true := by
  decide +kernel

def lpqOrder10Cert0791 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2405,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0791_valid : lpqSparseCertificateCheck lpqOrder10Cert0791 = true := by
  decide +kernel

end Erdos23
