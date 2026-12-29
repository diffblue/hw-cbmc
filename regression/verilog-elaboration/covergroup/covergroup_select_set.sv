// 19.6.1.3, 19.6.1.4: a cross set expression is a queue of CrossValType
// elements, which have a member for each coverpoint of the cross
module m;
  logic clk;
  logic [3:0] a, b;
  covergroup cg @(posedge clk);
    ca : coverpoint a;
    cb : coverpoint b;
    x : cross ca, cb { bins y = '{ '{1, 2}, '{1, 2, 3} }; }
  endgroup
endmodule
