module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1656 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4187,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9), (6, 9)],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1656_valid : lpqSparseCertificateCheck lpqOrder10Cert1656 = true := by
  decide +kernel

def lpqOrder10Cert1657 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4188,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1657_valid : lpqSparseCertificateCheck lpqOrder10Cert1657 = true := by
  decide +kernel

def lpqOrder10Cert1658 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4189,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1658_valid : lpqSparseCertificateCheck lpqOrder10Cert1658 = true := by
  decide +kernel

def lpqOrder10Cert1659 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4190,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1659_valid : lpqSparseCertificateCheck lpqOrder10Cert1659 = true := by
  decide +kernel

def lpqOrder10Cert1660 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4191,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1660_valid : lpqSparseCertificateCheck lpqOrder10Cert1660 = true := by
  decide +kernel

def lpqOrder10Cert1661 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4195,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(0, 7), (1, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1661_valid : lpqSparseCertificateCheck lpqOrder10Cert1661 = true := by
  decide +kernel

def lpqOrder10Cert1662 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4196,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1662_valid : lpqSparseCertificateCheck lpqOrder10Cert1662 = true := by
  decide +kernel

def lpqOrder10Cert1663 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4197,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1663_valid : lpqSparseCertificateCheck lpqOrder10Cert1663 = true := by
  decide +kernel

def lpqOrder10Cert1664 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4198,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1664_valid : lpqSparseCertificateCheck lpqOrder10Cert1664 = true := by
  decide +kernel

def lpqOrder10Cert1665 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4199,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1665_valid : lpqSparseCertificateCheck lpqOrder10Cert1665 = true := by
  decide +kernel

def lpqOrder10Cert1666 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4200,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1666_valid : lpqSparseCertificateCheck lpqOrder10Cert1666 = true := by
  decide +kernel

def lpqOrder10Cert1667 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4201,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1667_valid : lpqSparseCertificateCheck lpqOrder10Cert1667 = true := by
  decide +kernel

def lpqOrder10Cert1668 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4202,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1668_valid : lpqSparseCertificateCheck lpqOrder10Cert1668 = true := by
  decide +kernel

def lpqOrder10Cert1669 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4203,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1669_valid : lpqSparseCertificateCheck lpqOrder10Cert1669 = true := by
  decide +kernel

def lpqOrder10Cert1670 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4204,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1670_valid : lpqSparseCertificateCheck lpqOrder10Cert1670 = true := by
  decide +kernel

def lpqOrder10Cert1671 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4205,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1671_valid : lpqSparseCertificateCheck lpqOrder10Cert1671 = true := by
  decide +kernel

def lpqOrder10Cert1672 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4206,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1672_valid : lpqSparseCertificateCheck lpqOrder10Cert1672 = true := by
  decide +kernel

def lpqOrder10Cert1673 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4243,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1673_valid : lpqSparseCertificateCheck lpqOrder10Cert1673 = true := by
  decide +kernel

def lpqOrder10Cert1674 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4250,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8), (6, 9)],
  demands := [(2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1674_valid : lpqSparseCertificateCheck lpqOrder10Cert1674 = true := by
  decide +kernel

def lpqOrder10Cert1675 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4253,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(2, 3), (3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(132, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1675_valid : lpqSparseCertificateCheck lpqOrder10Cert1675 = true := by
  decide +kernel

def lpqOrder10Cert1676 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4254,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(4, 7), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1676_valid : lpqSparseCertificateCheck lpqOrder10Cert1676 = true := by
  decide +kernel

def lpqOrder10Cert1677 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4255,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8), (7, 9)],
  demands := [(2, 8), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1677_valid : lpqSparseCertificateCheck lpqOrder10Cert1677 = true := by
  decide +kernel

def lpqOrder10Cert1678 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4257,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (6, 9), (7, 9)],
  demands := [(1, 2), (2, 8), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1678_valid : lpqSparseCertificateCheck lpqOrder10Cert1678 = true := by
  decide +kernel

def lpqOrder10Cert1679 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4258,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8), (6, 9), (7, 9)],
  demands := [(2, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1679_valid : lpqSparseCertificateCheck lpqOrder10Cert1679 = true := by
  decide +kernel

end Erdos23
