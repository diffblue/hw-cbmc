module copy(input i, output o);
  assign o = i;
endmodule

module main(input clk, input [3:0] d);

  parameter P = 1;

  wire [3:0] o;

  // tri0 and tri1 nets in the blocks of a generate loop, some of which
  // have a driver for one of the bits (1800-2017 6.6.5)
  genvar g;

  generate
    for(g = 0; g < 4; g = g + 1) begin : blk
      tri0 t0;
      tri1 [1:0] t1;
      if(g % 2 == 0)
        assign t1[0] = d[g];
      assign o[g] = t0 | t1[0];
    end
  endgenerate

  // a tri1 net in a conditional generate block
  if(P) begin : cond
    tri1 t;
    wire q;
    copy c(t, q);
  end

  p0: assert property (@(posedge clk) blk[0].t0 == 0 && blk[3].t0 == 0);
  p1: assert property (@(posedge clk) blk[0].t1 == {1'b1, d[0]});
  p2: assert property (@(posedge clk) blk[1].t1 == 2'b11);
  p3: assert property (@(posedge clk) o == {1'b1, d[2], 1'b1, d[0]});
  p4: assert property (@(posedge clk) cond.t == 1 && cond.q == 1);

  // the bit that is driven is not pulled
  p5: assert property (@(posedge clk) blk[2].t1 == 2'b11);

endmodule
