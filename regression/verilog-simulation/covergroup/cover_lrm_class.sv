// Covergroups: the examples of covergroups in classes of 19.4.
module top;
  bit clk;

  // m_x and m_y are sampled on every change of m_z
  class xyz;
    bit [3:0] m_x;
    int m_y;
    bit m_z;
    covergroup cov1 @m_z; // embedded covergroup
      coverpoint m_x;
      coverpoint m_y;
    endgroup
    function new(); cov1 = new; endfunction
  endclass

  // two covergroups in a class; cv2 covers a local member, and it is not
  // constructed: no data is sampled
  class MC;
    logic [3:0] m_x;
    local logic m_z;
    bit m_e;
    covergroup cv1 @(posedge clk); coverpoint m_x; endgroup
    covergroup cv2 @m_e ; coverpoint m_z; endgroup
    function new(); cv1 = new; endfunction
  endclass

  class Helper;
    int m_ev;
  endclass

  class MyClass;
    Helper m_obj;
    int m_a;
    covergroup Cov @(m_obj.m_ev);
      coverpoint m_a;
    endgroup
    function new();
      m_obj = new;
      Cov = new; // Create embedded covergroup after creating m_obj
    endfunction
  endclass

  // an argument sets an option of the covergroup
  class C1;
    bit [7:0] x;
    covergroup cv (int arg) @(posedge clk);
      option.at_least = arg;
      coverpoint x;
    endgroup
    function new(int p1);
      cv = new(p1);
    endfunction
  endclass

  xyz o1 = new;
  MC o2 = new;
  MyClass o3 = new;
  C1 obj = new(4);
  int covered, total;
  real r;

  initial begin
    o1.m_x = 3; o1.m_z = 1;                 // a change of m_z: a sample
    o1.m_x = 4;                             // no sample
    #1 o1.m_x = 5; o1.m_z = 0;              // a sample
    r = o1.cov1.m_x.get_inst_coverage(covered, total);
    $display("xyz: %0d/%0d", covered, total);         // 3 and 5: 2/16
    o2.m_x = 7; o2.m_e = 1;
    #1 clk = 1; #1 clk = 0;
    r = o2.cv1.get_inst_coverage(covered, total);
    $display("MC: %0d/%0d %0d", covered, total, o2.cv2 == null);   // 1/16 1
    o3.m_a = 9; o3.m_obj.m_ev = 1;
    r = o3.Cov.get_inst_coverage(covered, total);
    $display("MyClass: %0d/%0d", covered, total);     // 1/64
    obj.x = 1;
    repeat (2) begin #1 clk = 1; #1 clk = 0; end
    r = obj.cv.get_inst_coverage(covered, total);
    // 3 clock ticks since the construction, with x = 0 or 1: 3 hits of
    // auto[0:3], less than at_least = 4
    $display("C1: %0d/%0d %0d", covered, total, obj.cv.option.at_least);  // 0/64 4
    #1 clk = 1; #1 clk = 0;
    r = obj.cv.get_inst_coverage(covered, total);
    $display("C1: %0d/%0d", covered, total);          // 4 hits: 1/64
  end
endmodule
