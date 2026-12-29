// Covergroups (19.3, 19.7.1): sampling at a clocking event, with a guard
// of the event, with type_option.strobe, and with ref arguments.
module top;
  logic clk = 0;
  logic [1:0] d = 0;
  bit en = 0;

  // sampled when the clocking event occurs: sees the value of d before the
  // nonblocking assignment of the same clock edge
  covergroup cn @(posedge clk);
    cz : coverpoint d { bins z = {0}; }
    c3 : coverpoint d { bins t = {3}; }
    cd : coverpoint d;
  endgroup

  // sampled at the end of the time step (19.7.1): sees the new value of d
  covergroup cs @(posedge clk);
    type_option.strobe = 1;
    cz : coverpoint d { bins z = {0}; }
    c3 : coverpoint d { bins t = {3}; }
    cd : coverpoint d;
  endgroup

  // the event has a guard: sampled at the clock edges with en
  covergroup ce @(posedge clk iff en);
    cd : coverpoint d;
  endgroup

  // the clock and the variable are ref arguments (19.3)
  covergroup cr (ref logic c, ref logic [1:0] x) @(negedge c);
    cx : coverpoint x;
  endgroup

  cn n = new;
  cs s = new;
  ce e = new;
  cr r = new(clk, d);

  always #5 clk = ~clk;
  always @(posedge clk) d <= d + 1;

  task show;
    $display("%0t: cn %0.0f %0.0f %0.0f  cs %0.0f %0.0f %0.0f  ce %0.0f  cr %0.0f", $time,
             n.cz.get_inst_coverage(), n.c3.get_inst_coverage(), n.cd.get_inst_coverage(),
             s.cz.get_inst_coverage(), s.c3.get_inst_coverage(), s.cd.get_inst_coverage(),
             e.get_inst_coverage(), r.get_inst_coverage());
  endtask

  initial begin
    // posedge at 5: d is 0, then 1.  cn samples 0, cs samples 1; ce is not
    // sampled (en = 0).  negedge at 10: cr samples 1.
    #12 show;       // cn 100 0 25  cs 0 0 25  ce 0  cr 25
    en = 1;
    // posedge at 15: d is 1, then 2; posedge at 25: d is 2, then 3.
    // cn has 0, 1, 2; cs has 1, 2, 3; ce has 1, 2; cr (at 10, 20, 30) 1, 2, 3
    #20 show;       // cn 100 0 75  cs 0 100 75  ce 50  cr 75
    // posedge at 35: d is 3, then 0: cn has 3, cs has 0, ce has 3; cr (40): 0
    #10 show;       // cn 100 100 100  cs 100 100 100  ce 75  cr 100
    $finish;
  end
endmodule
