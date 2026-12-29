// Block event expressions (19.3) name the blocks of the instance of the
// scope of the covergroup: the covergroup of each instance of `child`
// samples at the end of the block `work` of its own instance; `u1.work`
// is the block of the instance u1.
module child #(parameter int ID = 0) (input logic go);
  int n = 0;

  function int trace(int v);
    $display("%0t %m: %0d", $time, v);
    return v;
  endfunction

  covergroup local_cg @@(end work);
    cn : coverpoint trace(n) { bins b[] = {1, 2, 10, 20}; }
  endgroup
  local_cg lc = new;

  always @(posedge go) begin : work
    n = n + ID;
  end
endmodule

module top;
  logic g1 = 0, g2 = 0;
  child #(1) u1(g1);
  child #(10) u2(g2);

  covergroup cg_u1 @@(end u1.work);
    cn : coverpoint u1.n { bins b[] = {1, 2, 10}; }
  endgroup
  cg_u1 c = new;

  // time 1: u1.work, n of u1 = 1: the covergroup of u1 and cg_u1 sample 1
  // time 2: u2.work, n of u2 = 10: the covergroup of u2 samples 10
  // time 4: u1.work, n of u1 = 2: the covergroup of u1 and cg_u1 sample 2
  // u1: 1, 2: 50%; u2: 10: 25%; cg_u1: 1, 2: 66.67%
  initial begin
    #1 g1 = 1;
    #1 g2 = 1;
    #1 g1 = 0;
    #1 g1 = 1;
    #1 $display("u1 %0.2f u2 %0.2f cg_u1 %0.2f", u1.lc.get_inst_coverage(),
                u2.lc.get_inst_coverage(), c.get_inst_coverage());
  end
endmodule
