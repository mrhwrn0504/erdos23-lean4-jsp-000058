module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1680 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4308,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1680_valid : lpqSparseCertificateCheck lpqOrder10Cert1680 = true := by
  decide +kernel

def lpqOrder10Cert1681 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4319,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (5, 8), (6, 8), (8, 9)],
  demands := [(1, 3), (3, 8), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1681_valid : lpqSparseCertificateCheck lpqOrder10Cert1681 = true := by
  decide +kernel

def lpqOrder10Cert1682 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4320,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8), (8, 9)],
  demands := [(1, 2), (1, 3), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(185, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1682_valid : lpqSparseCertificateCheck lpqOrder10Cert1682 = true := by
  decide +kernel

def lpqOrder10Cert1683 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4321,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(4, 8), (5, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1683_valid : lpqSparseCertificateCheck lpqOrder10Cert1683 = true := by
  decide +kernel

def lpqOrder10Cert1684 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4322,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(4, 7), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1684_valid : lpqSparseCertificateCheck lpqOrder10Cert1684 = true := by
  decide +kernel

def lpqOrder10Cert1685 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4324,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1685_valid : lpqSparseCertificateCheck lpqOrder10Cert1685 = true := by
  decide +kernel

def lpqOrder10Cert1686 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4329,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1686_valid : lpqSparseCertificateCheck lpqOrder10Cert1686 = true := by
  decide +kernel

def lpqOrder10Cert1687 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4338,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1687_valid : lpqSparseCertificateCheck lpqOrder10Cert1687 = true := by
  decide +kernel

def lpqOrder10Cert1688 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4339,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(4, 8), (5, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1688_valid : lpqSparseCertificateCheck lpqOrder10Cert1688 = true := by
  decide +kernel

def lpqOrder10Cert1689 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4340,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(4, 8), (5, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1689_valid : lpqSparseCertificateCheck lpqOrder10Cert1689 = true := by
  decide +kernel

def lpqOrder10Cert1690 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4367,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (6, 9), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1690_valid : lpqSparseCertificateCheck lpqOrder10Cert1690 = true := by
  decide +kernel

def lpqOrder10Cert1691 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4373,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1691_valid : lpqSparseCertificateCheck lpqOrder10Cert1691 = true := by
  decide +kernel

def lpqOrder10Cert1692 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4438,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (6, 9)],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1692_valid : lpqSparseCertificateCheck lpqOrder10Cert1692 = true := by
  decide +kernel

def lpqOrder10Cert1693 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4441,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (6, 8), (6, 9)],
  demands := [(0, 7), (1, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1693_valid : lpqSparseCertificateCheck lpqOrder10Cert1693 = true := by
  decide +kernel

def lpqOrder10Cert1694 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4451,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (6, 7), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1694_valid : lpqSparseCertificateCheck lpqOrder10Cert1694 = true := by
  decide +kernel

def lpqOrder10Cert1695 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4452,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1695_valid : lpqSparseCertificateCheck lpqOrder10Cert1695 = true := by
  decide +kernel

def lpqOrder10Cert1696 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4457,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1696_valid : lpqSparseCertificateCheck lpqOrder10Cert1696 = true := by
  decide +kernel

def lpqOrder10Cert1697 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4476,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1697_valid : lpqSparseCertificateCheck lpqOrder10Cert1697 = true := by
  decide +kernel

def lpqOrder10Cert1698 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4477,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1698_valid : lpqSparseCertificateCheck lpqOrder10Cert1698 = true := by
  decide +kernel

def lpqOrder10Cert1699 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4481,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1699_valid : lpqSparseCertificateCheck lpqOrder10Cert1699 = true := by
  decide +kernel

def lpqOrder10Cert1700 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4482,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1700_valid : lpqSparseCertificateCheck lpqOrder10Cert1700 = true := by
  decide +kernel

def lpqOrder10Cert1701 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4483,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1701_valid : lpqSparseCertificateCheck lpqOrder10Cert1701 = true := by
  decide +kernel

def lpqOrder10Cert1702 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4485,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (6, 7), (6, 9)],
  demands := [(0, 8), (1, 8), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1702_valid : lpqSparseCertificateCheck lpqOrder10Cert1702 = true := by
  decide +kernel

def lpqOrder10Cert1703 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4491,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1703_valid : lpqSparseCertificateCheck lpqOrder10Cert1703 = true := by
  decide +kernel

end Erdos23
