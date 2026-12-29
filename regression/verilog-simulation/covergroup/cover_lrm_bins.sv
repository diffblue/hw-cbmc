// Covergroups: the examples of 19.5.1 (bins for values).
module top;
  bit clk;
  bit [9:0] v_a;
  bit [3:0] f;
  int va, vb;

  // 19.5.1: the 13 values are distributed as <1,2,3>, <4,5,6>, <7,8,9>,
  // <10,1,4,7>: duplicate values are retained.
  covergroup cf @(posedge clk);
    coverpoint f { bins fixed [4] = { [1:10], 1, 4, 7 }; }
  endgroup

  // 19.5.1: a has the values 0 to 63 and 65; b[] is 65 bins b[127] ...
  // b[191] (the ranges overlap); c[] is c[200], c[201], c[202]; d has
  // 1000 to 1023 ($ is the maximum value of v_a); every other value is
  // in its own bin others[value].
  covergroup cg @(posedge clk);
    coverpoint v_a
    {
      bins a = { [0:63],65 };
      bins b[] = { [127:150],[148:191] }; // note overlapping values
      bins c[] = { 200,201,202 };
      bins d = { [1000:$] };
      bins others[] = default;
    }
  endgroup

  // 19.5.1: a generic covergroup; the values of the bins are arguments.
  covergroup gen (ref int ra, input int low, int high ) @(posedge clk);
    coverpoint ra // sample variable passed by reference
    {
      bins good = { [low : high] };
      bins bad[] = default;
    }
  endgroup

  cf c0 = new;
  cg c = new;
  gen c1 = new( va, 0, 50 );    // cover variable va in the range 0 to 50
  gen c2 = new( vb, 120, 600 ); // cover variable vb in the range 120 to 600
  int cov, tot;
  real r;

  task automatic tick; #1 clk = 1; #1 clk = 0; endtask

  initial begin
    r = c.get_inst_coverage(cov, tot);
    $display("cg: %0d bins", tot);              // 1 + 65 + 3 + 1 = 70
    // fixed[0] = <1,2,3>, fixed[3] = <10,1,4,7>: 1 is in both; 4 is in
    // fixed[1] and fixed[3]; 9 in fixed[2]; 0 in no bin
    f = 1; tick; f = 4; tick; f = 9; tick; f = 0; tick;
    // a: 0 (also at the four clock ticks before) and 65: 6 hits; 64 is in
    // others[64] (twice); b[148] once; d: 1023; 999 is in others[999].
    // c1 (va): 0 four times and 50 are good, 51 is in bad[51] (6 ticks);
    // c2 (vb): 0 and 50 are in bad[0] and bad[50], 120 and 600 are good
    v_a = 0; va = 50; vb = 50; tick;
    v_a = 65; va = 51; vb = 120; tick;
    v_a = 64; tick;
    v_a = 148; tick;
    v_a = 1023; tick;
    v_a = 999; tick;
    v_a = 64; vb = 600; tick;
  end
endmodule
