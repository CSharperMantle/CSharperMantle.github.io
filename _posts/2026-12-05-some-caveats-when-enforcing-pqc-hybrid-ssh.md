---
layout: post
title: Some caveats when enforcing PQC-hybrid SSH
date: 2026-12-05T18:21:59+08:00
lang: en
tags: topic:misc cryptography
---

In light of a very recent [NSA advisory](https://media.defense.gov/2026/Dec/01/2004039413/-1/-1/0/CSA_Immediate_Actions_Push_Toward_PQC.PDF) and [an analysis by Filippo Valsorda](https://words.filippo.io/nsa-advisory/), I'm rotating <abbr title="Secure Shell">SSH</abbr> keys and enforcing <abbr title="Post-Quantum Cryptography">PQC</abbr>-hybrid algorithms in <abbr title="Secure Shell">SSH</abbr> connections. It turns out not to be so straightforward.

## Key algorithm

There are two versions of <abbr title="Post-Quantum Cryptography">PQC</abbr>-hybrid key algorithms available in OpenSSH:

* `ssh-mldsa44-ed25519@openssh.com`, `ssh-mldsa44-ed25519-cert-v01@openssh.com`: These are the experimental version [shipped since OpenSSH 10.4](https://www.openssh.org/txt/release-10.4).
* `ssh-mldsa44-ed25519`, `ssh-mldsa44-ed25519-cert`: These are the stable version [shipped since OpenSSH 10.6](https://www.openssh.org/txt/release-10.6). They deprecate the `@openssh.com` variants.

These are not compatible. If you generate keys with `ssh-keygen -t mldsa44-ed25519` on ssh(1) `>=10.4 <10.6`, they will *not* be recognized by sshd(8) `>=10.6`.

### [Win32-OpenSSH](https://github.com/PowerShell/Win32-OpenSSH)

This is the "recommended" Windows port of OpenSSH. Unfortunately, its latest release as of this writing is [10.4.0.0p1](https://github.com/PowerShell/Win32-OpenSSH/releases/tag/10.4.0.0p1-Preview).

```console
> ssh -V
OpenSSH_for_Windows_10.4p1 Win32-OpenSSH-GitHub, LibreSSL 4.3.3
> ssh -Q key
ssh-ed25519
ssh-ed25519-cert-v01@openssh.com
sk-ssh-ed25519@openssh.com
sk-ssh-ed25519-cert-v01@openssh.com
ssh-mldsa44-ed25519@openssh.com
ssh-mldsa44-ed25519-cert-v01@openssh.com
ecdsa-sha2-nistp256
ecdsa-sha2-nistp256-cert-v01@openssh.com
ecdsa-sha2-nistp384
ecdsa-sha2-nistp384-cert-v01@openssh.com
ecdsa-sha2-nistp521
ecdsa-sha2-nistp521-cert-v01@openssh.com
sk-ecdsa-sha2-nistp256@openssh.com
sk-ecdsa-sha2-nistp256-cert-v01@openssh.com
ssh-rsa
ssh-rsa-cert-v01@openssh.com
```

See also [PowerShell/Win32-OpenSSH#2504](https://github.com/PowerShell/Win32-OpenSSH/issues/2504) for a release request.

## <abbr title="Key Exchange">KEX</abbr> algorithm

<abbr title="Key Exchange">KEX</abbr> algorithms are negotiated by both client and server, so both sides need to be constrained.

You can confirm the supported <abbr title="Key Exchange">KEX</abbr> algorithms as follows:

```console
> ssh -Q kex
diffie-hellman-group1-sha1
diffie-hellman-group14-sha1
diffie-hellman-group14-sha256
diffie-hellman-group16-sha512
diffie-hellman-group18-sha512
diffie-hellman-group-exchange-sha1
diffie-hellman-group-exchange-sha256
ecdh-sha2-nistp256
ecdh-sha2-nistp384
ecdh-sha2-nistp521
curve25519-sha256
curve25519-sha256@libssh.org
sntrup761x25519-sha512
sntrup761x25519-sha512@openssh.com
mlkem768x25519-sha256
```

On the client side, <abbr title="Post-Quantum Cryptography">PQC</abbr>-hybrid <abbr title="Key Exchange">KEX</abbr> is enforced as follows:

```plain-text
# ~/.ssh/config
Host *
  KexAlgorithms sntrup761x25519-sha512,sntrup761x25519-sha512@openssh.com,mlkem768x25519-sha256
```

On the server side, I use drop-in files to configure sshd(8):

```plain-text
# /etc/ssh/sshd_config.d/90-pqc.conf
KexAlgorithms sntrup761x25519-sha512,sntrup761x25519-sha512@openssh.com,mlkem768x25519-sha256
```

### [Open Remote - SSH](https://open-vsx.org/extension/jeanp413/open-remote-ssh) (`jeanp413.open-remote-ssh`)

This is a remote extension for [VSCodium](https://github.com/VSCodium/vscodium). Its bundled client doesn't support <abbr title="Post-Quantum Cryptography">PQC</abbr>-hybrid <abbr title="Key Exchange">KEX</abbr>. This would lead to failures when connecting to enforced sshd(8):

```plain-text
[Info - 10:14:09.435] jeanp413.open-remote-ssh/0.6.2 (10.0.26340 win32 x64) vscode/1.143.1 (VSCodium)
[Info - 10:14:09.458] Resolving ssh remote authority 'ssh-remote+loongcatbox_702' (attempt #1)
[Trace - 10:14:09.490] SSH config raw SendEnv value: undefined
[Trace - 10:14:09.491] SendEnv patterns after normalization: []
[Trace - 10:14:09.509] Identity keys:
<...>
[Error - 10:14:09.553] Error resolving authority
Error: Handshake failed: no matching key exchange algorithm
    at u (c:\Users\Mantle Bao\.vscode-oss\extensions\jeanp413.open-remote-ssh-0.6.2-universal\lib\extension.js:1:415282)
    at doFatalError (c:\Users\Mantle Bao\.vscode-oss\extensions\jeanp413.open-remote-ssh-0.6.2-universal\lib\extension.js:1:415904)
    at F (c:\Users\Mantle Bao\.vscode-oss\extensions\jeanp413.open-remote-ssh-0.6.2-universal\lib\extension.js:1:369104)
    at e.exports.K (c:\Users\Mantle Bao\.vscode-oss\extensions\jeanp413.open-remote-ssh-0.6.2-universal\lib\extension.js:1:390316)
    at NullDecipher.decrypt (c:\Users\Mantle Bao\.vscode-oss\extensions\jeanp413.open-remote-ssh-0.6.2-universal\lib\extension.js:1:329307)
    at e.exports.M [as _parse] (c:\Users\Mantle Bao\.vscode-oss\extensions\jeanp413.open-remote-ssh-0.6.2-universal\lib\extension.js:1:222755)
    at e.exports.parse (c:\Users\Mantle Bao\.vscode-oss\extensions\jeanp413.open-remote-ssh-0.6.2-universal\lib\extension.js:1:227142)
    at Socket.<anonymous> (c:\Users\Mantle Bao\.vscode-oss\extensions\jeanp413.open-remote-ssh-0.6.2-universal\lib\extension.js:1:199497)
    at Socket.emit (node:events:514:28)
    at Socket.emit (node:domain:489:12)
    at addChunk (node:internal/streams/readable:568:12)
    at readableAddChunkPushByteMode (node:internal/streams/readable:519:3)
    at Readable.push (node:internal/streams/readable:399:5)
    at TCP.onStreamRead (node:internal/stream_base_commons:189:23)
```

A simple workaround is to use system's stock ssh.exe (on Windows) or ssh(1) (on *nix).

In settings.json, specify the "native" backend and the path to the executable:

```json
{
  "remote.SSH.connectionBackend": "native",
  "remote.SSH.path": "C:\\Program Files\\OpenSSH\\ssh.exe"
}
```

Then the connection should work with an enforced server.
