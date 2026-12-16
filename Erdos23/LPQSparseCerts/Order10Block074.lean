module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1776 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4610,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1776_valid : lpqSparseCertificateCheck lpqOrder10Cert1776 = true := by
  decide +kernel

def lpqOrder10Cert1777 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4611,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1777_valid : lpqSparseCertificateCheck lpqOrder10Cert1777 = true := by
  decide +kernel

def lpqOrder10Cert1778 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4612,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1778_valid : lpqSparseCertificateCheck lpqOrder10Cert1778 = true := by
  decide +kernel

def lpqOrder10Cert1779 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4613,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1779_valid : lpqSparseCertificateCheck lpqOrder10Cert1779 = true := by
  decide +kernel

def lpqOrder10Cert1780 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4614,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1780_valid : lpqSparseCertificateCheck lpqOrder10Cert1780 = true := by
  decide +kernel

def lpqOrder10Cert1781 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4617,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1781_valid : lpqSparseCertificateCheck lpqOrder10Cert1781 = true := by
  decide +kernel

def lpqOrder10Cert1782 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4618,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1782_valid : lpqSparseCertificateCheck lpqOrder10Cert1782 = true := by
  decide +kernel

def lpqOrder10Cert1783 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4619,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (2, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1783_valid : lpqSparseCertificateCheck lpqOrder10Cert1783 = true := by
  decide +kernel

def lpqOrder10Cert1784 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4620,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1784_valid : lpqSparseCertificateCheck lpqOrder10Cert1784 = true := by
  decide +kernel

def lpqOrder10Cert1785 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4621,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1785_valid : lpqSparseCertificateCheck lpqOrder10Cert1785 = true := by
  decide +kernel

def lpqOrder10Cert1786 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4622,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1786_valid : lpqSparseCertificateCheck lpqOrder10Cert1786 = true := by
  decide +kernel

def lpqOrder10Cert1787 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4623,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1787_valid : lpqSparseCertificateCheck lpqOrder10Cert1787 = true := by
  decide +kernel

def lpqOrder10Cert1788 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4624,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1788_valid : lpqSparseCertificateCheck lpqOrder10Cert1788 = true := by
  decide +kernel

def lpqOrder10Cert1789 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4625,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1789_valid : lpqSparseCertificateCheck lpqOrder10Cert1789 = true := by
  decide +kernel

def lpqOrder10Cert1790 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4626,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1790_valid : lpqSparseCertificateCheck lpqOrder10Cert1790 = true := by
  decide +kernel

def lpqOrder10Cert1791 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4630,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1791_valid : lpqSparseCertificateCheck lpqOrder10Cert1791 = true := by
  decide +kernel

def lpqOrder10Cert1792 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4631,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1792_valid : lpqSparseCertificateCheck lpqOrder10Cert1792 = true := by
  decide +kernel

def lpqOrder10Cert1793 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4632,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1793_valid : lpqSparseCertificateCheck lpqOrder10Cert1793 = true := by
  decide +kernel

def lpqOrder10Cert1794 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4633,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1794_valid : lpqSparseCertificateCheck lpqOrder10Cert1794 = true := by
  decide +kernel

def lpqOrder10Cert1795 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4634,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1795_valid : lpqSparseCertificateCheck lpqOrder10Cert1795 = true := by
  decide +kernel

def lpqOrder10Cert1796 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4635,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1796_valid : lpqSparseCertificateCheck lpqOrder10Cert1796 = true := by
  decide +kernel

def lpqOrder10Cert1797 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4637,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1797_valid : lpqSparseCertificateCheck lpqOrder10Cert1797 = true := by
  decide +kernel

def lpqOrder10Cert1798 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4638,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1798_valid : lpqSparseCertificateCheck lpqOrder10Cert1798 = true := by
  decide +kernel

def lpqOrder10Cert1799 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4639,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1799_valid : lpqSparseCertificateCheck lpqOrder10Cert1799 = true := by
  decide +kernel

end Erdos23
