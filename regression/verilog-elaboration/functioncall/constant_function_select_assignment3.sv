module main;

  // The bits of a variable that have not been assigned are x if the type is
  // four-valued, and 0 otherwise (1800-2017 Table 6-7).
  function automatic logic [7:0] four_valued();
    logic [7:0] v;
    v[3:0] = 5;
    four_valued = v;
  endfunction

  function automatic bit [7:0] two_valued();
    bit [7:0] v;
    v[3:0] = 5;
    two_valued = v;
  endfunction

  // The variables do not keep their values from one call to the next
  // (1800-2017 13.4.3).
  function automatic logic [3:0] fresh(input logic [1:0] index);
    logic [3:0] v;
    if(index == 0)
      v = 0;
    v[index] = 1;
    fresh = v;
  endfunction

  // Assignments of x and z
  function automatic logic [7:0] unknown();
    logic [7:0] v;
    v = 0;
    v[3:0] = 4'b1x0z;
    v[7] = 1'bx;
    unknown = v;
  endfunction

  // x and z are converted to 0 (1800-2017 6.11.2)
  function automatic bit [7:0] converted();
    bit [7:0] v;
    v = '1;
    v[3:0] = 4'b1x0z;
    v[7] = 1'bx;
    converted = v;
  endfunction

  // The write has no effect if the index has x (1800-2017 11.5.1).
  function automatic logic [3:0] unknown_index();
    logic [3:0] v;
    logic [1:0] i;
    v = 0;
    i = 2'b1x;
    v[i] = 1;
    v[i +: 2] = 3;
    unknown_index = v;
  endfunction

  localparam P0 = four_valued();
  localparam P1 = two_valued();
  localparam P2 = fresh(0);
  localparam P3 = fresh(1);
  localparam P4 = unknown();
  localparam P5 = converted();
  localparam P6 = unknown_index();

  p0: assert final (P0 === 8'bxxxx0101);
  p1: assert final (P1 === 5);
  p2: assert final (P2 === 1);
  p3: assert final (P3 === 4'bxx1x);
  p4: assert final (P4 === 8'bx0001x0z);
  p5: assert final (P5 === 8'b01111000);
  p6: assert final (P6 === 0);

  // the known bits can be selected
  p7: assert final (P0[3:0] == 5 && P0[2] && P0[1 +: 2] == 2);

  // the comparison is x
  r0: assert final (P0 == 5);
  r1: assert final (P3 == 2);

endmodule
