import os
import sys

import pytest

# the tests run against the package in the source directory
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import pyebmc  # noqa: E402

COUNTER = """
module counter(input clk, input rst);
  reg [3:0] cnt;
  initial cnt = 0;
  always @(posedge clk) cnt <= cnt + 1;
  p1: assert property (@(posedge clk) cnt <= 10);
  p2: assert property (@(posedge clk) cnt != 15);
  p3: assert property (@(posedge clk) cnt <= 15);
  c1: cover property (@(posedge clk) cnt == 3);
  c2: cover property (@(posedge clk) cnt == 20);
endmodule
"""


@pytest.fixture
def counter():
    with pyebmc.Design() as design:
        design.read_verilog_string(COUNTER, systemverilog=True)
        design.set_top("counter")
        design.elaborate()
        yield design
