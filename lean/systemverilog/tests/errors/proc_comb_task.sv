// a task called from always_comb shall not block (9.2.2.2.2); t2 blocks
// by calling t1
module m(input logic b, output logic a);
  task t1;
    @(b);
  endtask
  task t2;
    t1();
  endtask
  always_comb begin
    t2();
    a = b;
  end
endmodule
