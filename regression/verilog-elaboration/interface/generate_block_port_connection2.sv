// An interface port takes the parameters of the interface instance that
// it is connected to, also when that instance is in a named generate
// block and is given by a hierarchical name (1800-2017 23.6).
interface bus #(parameter P = 1);
  logic [3:0] d;
endinterface

module leaf(bus b, input clk);
  a: assert property (@(posedge clk) b.P == 8);

  // the default, fails
  b1: assert property (@(posedge clk) b.P == 1);
endmodule

module top(input clk);
  if(1) begin : g
    bus #(8) i();
  end

  for(genvar k = 0; k < 2; k++) begin : h
    bus #(7 + k) i();
  end

  if(1) begin : d
    bus i();
  end

  defparam d.i.P = 8;

  leaf l1(g.i, clk);
  leaf l2(.b(h[1].i), .clk(clk));
  leaf l3(d.i, clk);
endmodule
