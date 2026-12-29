-- IEEE 1076-2008 6.5.2: "the value of a linkage port may be read or
-- updated only by appearing as an actual corresponding to an interface
-- object of mode linkage"; likewise 1076-1993 4.3.2.
entity write_linkage_port is
  port(a : in bit; l : linkage bit);
end;
architecture rtl of write_linkage_port is
begin
  l <= a; -- illegal: l is a linkage port
end;
