// The conversions %u, %z and %v of $fscanf (1800-2017 21.3.4.3)
module main;
  int fd, r, i;
  logic [31:0] w, w2;
  logic [39:0] wide;
  logic [7:0] b;
  logic [3:0] n;
  string s;

  // 32-bit words in the byte order of the host, here little endian
  task put(logic [31:0] x);
    $fwrite(fd, "%c%c%c%c", x[7:0], x[15:8], x[23:16], x[31:24]);
  endtask

  task start;
    fd = $fopen("data_file_scanf_binary.out", "wb");
  endtask

  task open;
    $fclose(fd);
    fd = $fopen("data_file_scanf_binary.out", "rb");
  endtask

  task check(string line);
    r = $sscanf(line, "%v", b);
    $display("%s %0d %b", line, r, b);
  endtask

  initial begin
    // %u: two-valued data; white space and zeros are data
    start();
    put(32'h0a0d2000); put(32'h89abcdef); put(32'h76543201);
    put(32'hffffff12); put(32'h11111111); put(32'd55);
    $fwrite(fd, " 77 ");
    open();
    r = $fscanf(fd, "%u", w);
    $display("u %0d %h", r, w);
    // more than one word, the least significant one first
    r = $fscanf(fd, "%u", wide);
    $display("u %0d %h", r, wide);
    // the upper bits of the word are not used
    r = $fscanf(fd, "%u%*u%u%d", b, w, i);
    $display("u %0d %h %0d %0d", r, b, w, i);
    $fclose(fd);

    // %z: pairs of aval and bval
    start();
    put(32'h0000_ffff); put(32'h00ff_00ff);
    put(32'h1); put(32'h2); put(32'h80); put(32'h81);
    put(32'h5); put(32'h9);
    open();
    r = $fscanf(fd, "%z", w);
    $display("z %0d %b", r, w);
    r = $fscanf(fd, "%z%z", wide, n);
    $display("z %0d %b %b", r, wide, n);
    r = $fscanf(fd, "%z", w);
    $display("z %0d", r);
    $fclose(fd);

    // not enough data for the variable
    start();
    put(32'h1234); $fwrite(fd, "ab");
    open();
    w2 = 1;
    r = $fscanf(fd, "%u%u", w, w2);
    $display("short %0d %h %h", r, w, w2);
    $fclose(fd);

    // %v: the 4-state value of a strength
    check("St0"); check("Pu1"); check("StX"); check("HiZ");
    check("StL"); check("PuH"); check("650"); check(" We1");
    check("Xx1"); check("St"); check("St2"); check("891");
    r = $sscanf("St1 Pu0,HiZ", "%v %v,%v", w[0], w[1], w[2]);
    $display("v %0d %b", r, w[2:0]);
  end
endmodule
