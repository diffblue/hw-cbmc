interface bus #(parameter P = 1);
  logic [3:0] d;
endinterface

module leaf(bus b, input clk);
  a: assert property (@(posedge clk) b.P == 8);
endmodule

module top(input clk);
  // The interface instance is declared after the instance that it is
  // connected to.
  leaf l(g.i, clk);

  if(1) begin : g
    bus #(8) i();
  end
endmodule
