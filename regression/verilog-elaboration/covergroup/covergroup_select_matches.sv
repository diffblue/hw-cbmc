module m;
  logic clk;
  logic [3:0] a, b;
  covergroup cg @(posedge clk);
    ca : coverpoint a;
    cb : coverpoint b;
    x : cross ca, cb { bins y = x with (ca + cb < 4) matches 1.5; }
  endgroup
endmodule
