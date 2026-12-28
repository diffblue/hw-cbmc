// An interface port takes the parameters of the interface instance that
// it is connected to, also when that instance is given by a
// hierarchical name (1800-2017 23.6).
interface bus #(parameter P = 1);
  logic [3:0] d;
endinterface

module leaf(bus b, input clk);
  a: assert property (@(posedge clk) b.P == 8);

  // the default, fails
  b1: assert property (@(posedge clk) b.P == 1);
endmodule

module sub #(parameter Q = 8);
  bus #(Q) i();
endmodule

module top(input clk);
  bus #(8) i();
  sub s();
  sub #(7) t[2:1]();
  defparam t[2].Q = 8;

  leaf l1(s.i, clk);
  leaf l2($root.top.i, clk);
  leaf l3(t[2].i, clk);
endmodule
