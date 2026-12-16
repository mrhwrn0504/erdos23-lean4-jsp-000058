module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1704 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4492,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1704_valid : lpqSparseCertificateCheck lpqOrder10Cert1704 = true := by
  decide +kernel

def lpqOrder10Cert1705 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4493,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1705_valid : lpqSparseCertificateCheck lpqOrder10Cert1705 = true := by
  decide +kernel

def lpqOrder10Cert1706 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4494,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 5), (2, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1706_valid : lpqSparseCertificateCheck lpqOrder10Cert1706 = true := by
  decide +kernel

def lpqOrder10Cert1707 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4495,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1707_valid : lpqSparseCertificateCheck lpqOrder10Cert1707 = true := by
  decide +kernel

def lpqOrder10Cert1708 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4496,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1708_valid : lpqSparseCertificateCheck lpqOrder10Cert1708 = true := by
  decide +kernel

def lpqOrder10Cert1709 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4497,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1709_valid : lpqSparseCertificateCheck lpqOrder10Cert1709 = true := by
  decide +kernel

def lpqOrder10Cert1710 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4498,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1710_valid : lpqSparseCertificateCheck lpqOrder10Cert1710 = true := by
  decide +kernel

def lpqOrder10Cert1711 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4499,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1711_valid : lpqSparseCertificateCheck lpqOrder10Cert1711 = true := by
  decide +kernel

def lpqOrder10Cert1712 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4505,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1712_valid : lpqSparseCertificateCheck lpqOrder10Cert1712 = true := by
  decide +kernel

def lpqOrder10Cert1713 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4507,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(2, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1713_valid : lpqSparseCertificateCheck lpqOrder10Cert1713 = true := by
  decide +kernel

def lpqOrder10Cert1714 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4508,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1714_valid : lpqSparseCertificateCheck lpqOrder10Cert1714 = true := by
  decide +kernel

def lpqOrder10Cert1715 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4509,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1715_valid : lpqSparseCertificateCheck lpqOrder10Cert1715 = true := by
  decide +kernel

def lpqOrder10Cert1716 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4510,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1716_valid : lpqSparseCertificateCheck lpqOrder10Cert1716 = true := by
  decide +kernel

def lpqOrder10Cert1717 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4515,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1717_valid : lpqSparseCertificateCheck lpqOrder10Cert1717 = true := by
  decide +kernel

def lpqOrder10Cert1718 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4516,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1718_valid : lpqSparseCertificateCheck lpqOrder10Cert1718 = true := by
  decide +kernel

def lpqOrder10Cert1719 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4517,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1719_valid : lpqSparseCertificateCheck lpqOrder10Cert1719 = true := by
  decide +kernel

def lpqOrder10Cert1720 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4518,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1720_valid : lpqSparseCertificateCheck lpqOrder10Cert1720 = true := by
  decide +kernel

def lpqOrder10Cert1721 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4519,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1721_valid : lpqSparseCertificateCheck lpqOrder10Cert1721 = true := by
  decide +kernel

def lpqOrder10Cert1722 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4520,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1722_valid : lpqSparseCertificateCheck lpqOrder10Cert1722 = true := by
  decide +kernel

def lpqOrder10Cert1723 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4521,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1723_valid : lpqSparseCertificateCheck lpqOrder10Cert1723 = true := by
  decide +kernel

def lpqOrder10Cert1724 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4522,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1724_valid : lpqSparseCertificateCheck lpqOrder10Cert1724 = true := by
  decide +kernel

def lpqOrder10Cert1725 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4525,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1725_valid : lpqSparseCertificateCheck lpqOrder10Cert1725 = true := by
  decide +kernel

def lpqOrder10Cert1726 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4526,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1726_valid : lpqSparseCertificateCheck lpqOrder10Cert1726 = true := by
  decide +kernel

def lpqOrder10Cert1727 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4527,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1727_valid : lpqSparseCertificateCheck lpqOrder10Cert1727 = true := by
  decide +kernel

end Erdos23
