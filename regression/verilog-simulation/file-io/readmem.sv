// $readmemb, $readmemh, $writememb and $writememh (1800-2017 21.4, 21.5)
module main;
  int fd, r;
  logic [7:0] m [0:7], down [7:0];
  logic [3:0] two [0:1][0:2];
  bit [7:0] asc [int];
  bit [7:0] q [$] = '{1, 2, 3};
  string line, name = "data_readmem.out";

  task put(string s);
    fd = $fopen(name, "w");
    $fdisplay(fd, "%s", s);
    $fclose(fd);
    foreach(m[i]) m[i] = 0;
  endtask

  task show(string s);
    $display("%s: %h %h %h %h %h %h %h %h", s,
      m[0], m[1], m[2], m[3], m[4], m[5], m[6], m[7]);
  endtask

  task cat;
    fd = $fopen(name, "r");
    while($fgets(line, fd) != 0) $write("> %s", line);
    $fclose(fd);
  endtask

  initial begin
    put("// comment\n01 02 /* 03\n 04 */ 0_5\n06 x7 zz 8 9");
    $readmemh(name, m);
    show("all");
    put("11 22 33");
    $readmemh(name, m, 5);
    show("start");
    put("11 22 33");
    $readmemh(name, m, 2, 4);
    show("range");
    put("11 22 33");
    $readmemh(name, m, 4, 2);
    show("down");
    put("@6 66 77 @1 11 @a");
    $readmemh(name, m);
    show("address");
    put("1010 11 1x0z");
    $readmemb(name, m, 0, 2);
    $display("%b %b %b", m[0], m[1], m[2]);
    // the lowest address first, whatever the direction of the range
    put("1 2 3 4 5 6 7 8");
    $readmemh(name, down);
    $display("%h %h", down[0], down[7]);
    // the rows of a memory with several dimensions
    put("1 2 3 @1 4 5 6");
    $readmemh(name, two);
    $display("%h %h %h %h", two[0][0], two[0][2], two[1][0], two[1][2]);
    put("@10 aa bb @1000 cc");
    $readmemh(name, asc);
    $display("%0d: %h %h %h", asc.num(), asc[16], asc[17], asc['h1000]);
    put("a b c");
    $readmemh(name, q);
    $display("%0d: %h %h %h", q.size(), q[0], q[1], q[2]);

    m = '{1, 2, 8'hx, 8'hz, 5, 6, 7, 8};
    $writememh(name, m);
    cat();
    $writememb(name, m, 1, 2);
    cat();
    $writememh(name, two);
    cat();
    $writememh(name, asc);
    cat();
  end
endmodule
